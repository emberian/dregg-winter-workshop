import Dsig.Hypergraph.Terms

/-! # `Dsig.Hypergraph.WeldGadgets`: the word gadgets of the Pancake/Catena weld, with soundness

The gadgets `crates/dsig-hypergraph/src/pancake_catena_weld.rs` (`Lower`) writes into one
`OpenHypergraph` when it lowers a region of 64-bit words to `F_p` (Law #1 inventory, M11),
written as Lean generators that follow the Rust code edge for edge, and the facts each one
forces on every assignment that satisfies its edges and whose zero-check wires are `0`. The
order was transcribed by reading the Rust; no test yet checks the emitted edges against the Rust
builder's byte for byte (that check comes with the lowering, before the Rust one is deleted).

A generator is a function `LSt → α × LSt`. `LSt` keeps the wires, edges, witness inputs and
zero-check outputs newest first; the Rust builder appends, so the netlist is the reverse.
Every constraint can be gated by an activity wire `act` (the Rust `Option<WireId>`): the
zero check is then `act * expr`, and the facts hold when `v act = 1` (`On v act`). Lookups are
not gated, as in Rust: their indices must be in the table on every path.

Facts (each for an assignment `v` with `Sat st' v`, `On v act`, `Inv` on the start state):
* `boolW_sound`: the witness is `0` or `1`;
* `eqW_sound`: `e = 1` iff `x = y`, `e` is `0` or `1`;
* `ltuW_sound`: on `x, y < 2^w` (`w ≤ 59`), `c = 1` iff `x < y`, `c` is `0` or `1`;
* `allocRanged_sound`: the recomposed limbs are `< 2^bits` (`bits ≤ 59`);
* `checkRange_sound`: `x < 2^bits`;
* `splitW_sound`: `q = x / 2^k`, `r = x % 2^k`, `q < 2^(b - k)` (`k < b ≤ 59`);
* `divremW_sound`: `d > 0`, `q = x / d`, `r = x % d` (`x < 2^59`, `d < 2^bd`, `bq + bd ≤ 59`);
* `muxW_sound`: `nz (t - e) + e` is `t` at `nz = 1` and `e` at `nz = 0`;
* `bitsW_sound` (`Lower::bits_of`, with its width-1 and constant shortcuts): on `x < 2^w`
  (`w ≤ 59`), wire `i` of the list carries bit `i` of `x`;
* `bitwiseW_sound` (the `And`/`Or`/`Xor` recombination of `Lower::word_op`): on `x < 2^bx`,
  `y < 2^by` (`≤ 59`) the result is `x &&& y`, `x ||| y` or `x ^^^ y`, below `2^(min bx by)` for
  `And` and `2^(max bx by)` otherwise. The bit-level identity is `bsum_bitwise`: the sum
  `Σ 2^i f(x_i, y_i)` over enough bits is the bitwise operation.

Falsifiers (`decide +kernel` on concrete states): `falsifier_range_top_limb` (a 4-bit check without the
shifted top-limb read accepts the limb `16`; the real one rejects it), `falsifier_ltu_boolean`
(without booleanity `c = 2` with gap `1` solves the comparison identity at `0 < 1`),
`falsifier_divrem_remainder` (without `d - 1 = r + g`, `7 = 2 * 2 + 3` passes with `r = 3 ≥ d`),
`falsifier_bits_recomposition` (without the recomposition check the bits `(0, 1)` pass for `x = 1`).

The algebra goes through `iv`, a field element's value as an integer: every gadget identity is
an integer polynomial in values `< 2^59` whose magnitude is below `p`, so it holds in `F_p` iff it
holds in `Z` (`iv_*` push `iv` through the operations, `omega` closes the integer goal).

Not here (open, M11): the lowering of whole regions (`Lower::region`: word nodes with their static
widths, the `And` mask shortcut, `Gamma` with activity wires, `Theta`, `Embed`, `Narrow`, `Box`
by splice) and its soundness theorem, the emission of pinned circuits, and the switch of the
Rust weld to them.
-/
namespace Dsig.Hypergraph.Weld

open Dsig.Piop
open Dsig.Hypergraph

set_option autoImplicit false

/-! ## Integer values -/

theorem p61_lit : p61 = 2287828610704211969 := rfl

/-- A field element's value as an integer. -/
abbrev iv (a : Fp61) : Int := (a.val : Int)

theorem iv_lt (a : Fp61) : iv a < 2287828610704211969 := by
  have := a.isLt; rw [p61_lit] at this; simp only [iv]; omega
theorem iv_nonneg (a : Fp61) : 0 ≤ iv a := by simp only [iv]; omega
theorem iv_add (a b : Fp61) : iv (Fp61.add a b) = (iv a + iv b) % 2287828610704211969 := by
  simp only [iv, Fp61.add_val, p61_lit]; omega
theorem iv_mul (a b : Fp61) : iv (Fp61.mul a b) = (iv a * iv b) % 2287828610704211969 := by
  simp only [iv, Fp61.mul_val, p61_lit, Int.natCast_emod, Int.natCast_mul]; rfl
theorem iv_neg (a : Fp61) : iv (Fp61.neg a) = (- iv a) % 2287828610704211969 := by
  have ha := a.isLt
  simp only [iv, Fp61.neg_val]; rw [p61_lit] at *; omega
theorem iv_one : iv Fp61.one = 1 := rfl
theorem iv_zero : iv Fp61.zero = 0 := rfl
theorem iv_ofNat (n : Nat) (h : n < 2287828610704211969) : iv (Fp61.ofNat n) = n := by
  simp only [iv, Fp61.ofNat, p61_lit]; rw [Nat.mod_eq_of_lt h]
theorem eq_zero_iff_iv (a : Fp61) : a = Fp61.zero ↔ iv a = 0 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; apply Fp61.ext; simp only [iv] at h; show a.val = 0; omega
theorem eq_one_iff_iv (a : Fp61) : a = Fp61.one ↔ iv a = 1 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; apply Fp61.ext; simp only [iv] at h; show a.val = 1; omega

theorem emod_l_add (x y : Int) :
    (x % 2287828610704211969 + y) % 2287828610704211969 = (x + y) % 2287828610704211969 :=
  Int.emod_add_emod x _ y
theorem emod_r_add (x y : Int) :
    (x + y % 2287828610704211969) % 2287828610704211969 = (x + y) % 2287828610704211969 :=
  Int.add_emod_emod x y _
theorem emod_l_mul (x y : Int) :
    (x % 2287828610704211969 * y) % 2287828610704211969 = (x * y) % 2287828610704211969 := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
theorem emod_r_mul (x y : Int) :
    (x * (y % 2287828610704211969)) % 2287828610704211969 = (x * y) % 2287828610704211969 := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
theorem emod_neg (x : Int) :
    (- (x % 2287828610704211969)) % 2287828610704211969 = (- x) % 2287828610704211969 := by omega
theorem emod_l_sub (x y : Int) :
    (x % 2287828610704211969 - y) % 2287828610704211969 = (x - y) % 2287828610704211969 :=
  Int.emod_sub_emod x _ y
theorem emod_r_sub (x y : Int) :
    (x - y % 2287828610704211969) % 2287828610704211969 = (x - y) % 2287828610704211969 :=
  Int.sub_emod_emod x y _

/-- A product `x * y` of values with `x y < 2^59 * 2^59` is not reduced as an integer here;
gadgets that multiply two variable wires bound the product themselves. -/
theorem pow59 : (2 : Nat) ^ 59 = 576460752303423488 := by decide

/-! ## Witness hints

How the honest prover computes a witness wire from wires created before it (the values the Rust
`Lower` computes in honest mode). An `HExpr` is a natural number computed from canonical wire
values; it is never read by the constraints, so a wrong hint gives an unsatisfied circuit, not an
unsound one. -/

inductive HExpr where
  | wire (w : Nat)
  | lit (n : Nat)
  /-- `a - b`, `0` when `b > a` (`saturating_sub`). -/
  | satSub (a b : HExpr)
  /-- `a / d` and `a % d`, both `0` when `d = 0` (`checked_div`/`checked_rem`, `(0, 0)` else). -/
  | div (a d : HExpr)
  | mod (a d : HExpr)
  | shr (a : HExpr) (k : Nat)
  | band (a : HExpr) (m : Nat)
  | addc (a : HExpr) (c : Nat)
  /-- `[a < b]`, `[a = b]`. -/
  | lt (a b : HExpr)
  | eq (a b : HExpr)
  /-- `b - 1 - a` when `a < b`, else `a - b` (the gap of `Lower::ltu`). -/
  | gap (a b : HExpr)
  /-- `a`, or `0` when `a ≥ 2^bits` (`alloc_ranged` on a value that does not fit). -/
  | fit (bits : Nat) (a : HExpr)
  deriving DecidableEq, Repr

inductive Hint where
  | val (e : HExpr)
  /-- `(x - y)⁻¹`, `0` when `x = y`. -/
  | invDiff (x y : Nat)
  deriving DecidableEq, Repr

/-! ## Generator state -/

structure LSt where
  nw : Nat
  sorts : List WSort
  edges : List Edge
  wit : List Nat
  zeros : List Nat
  one : Option Nat
  consts : List (Nat × Fp61)
  /-- `(witness wire, hint)`, newest first; attached by the lowering (`WeldRegion.lean`). -/
  hints : List (Nat × Hint) := []

/-- The table of every range lookup: `[0, 2^8)`. -/
def rangeTable : List Fp61 := (List.range 256).map Fp61.ofNat

/-- A fresh wire. -/
def fresh (s : WSort) (st : LSt) : Nat × LSt :=
  (st.nw, { st with nw := st.nw + 1, sorts := s :: st.sorts })

/-- One edge with one fresh `Field` target (Rust `Builder::edge` for a one-output op). -/
def edge1 (op : Op) (pl : List Fp61) (ins : List Nat) (st : LSt) : Nat × LSt :=
  (st.nw, { st with nw := st.nw + 1, sorts := WSort.field :: st.sorts, edges := (⟨op, pl, ins, [st.nw]⟩ : Edge) :: st.edges })

/-- `Lower::wit`: a fresh witness input. -/
def witW (s : WSort) (st : LSt) : Nat × LSt :=
  (st.nw, { st with nw := st.nw + 1, sorts := s :: st.sorts, wit := st.nw :: st.wit })

/-- `Lower::konst`. -/
def konstW (c : Fp61) (st : LSt) : Nat × LSt :=
  let (w, st) := edge1 (.const c) [] [] st
  (w, { st with consts := (w, c) :: st.consts })

/-- `Lower::one`: one shared constant `1`. -/
def oneW (st : LSt) : Nat × LSt :=
  match st.one with
  | some w => (w, st)
  | none =>
    let (w, st) := konstW Fp61.one st
    (w, { st with one := some w })

def addW (a b : Nat) : LSt → Nat × LSt := edge1 .add [] [a, b]
def mulW (a b : Nat) : LSt → Nat × LSt := edge1 .mul [] [a, b]
def scaleW (c : Fp61) (a : Nat) : LSt → Nat × LSt := edge1 (.scale c) [] [a]

/-- Gate an `Index` wire by a `Field` activity bit: `eff = act * idx` (sort `Index`). -/
def gateIndexW (act idx : Nat) (st : LSt) : Nat × LSt :=
  (st.nw, { st with nw := st.nw + 1, sorts := WSort.index :: st.sorts,
                    edges := (⟨.gateIndex, [], [act, idx], [st.nw]⟩ : Edge) :: st.edges })

/-- `Lower::sub`: `a + (-1) b`. -/
def subW (a b : Nat) (st : LSt) : Nat × LSt :=
  let (nb, st) := scaleW (Fp61.neg Fp61.one) b st
  addW a nb st

/-- `Lower::zero`: the check `expr = 0`, gated as `act * expr` when `act` is given. -/
def zeroW (expr : Nat) (act : Option Nat) (st : LSt) : LSt :=
  match act with
  | none => { st with zeros := expr :: st.zeros }
  | some a =>
    let (z, st) := mulW a expr st
    { st with zeros := z :: st.zeros }

/-- `Lower::lookup`: a fresh `Index` witness read through the range table. -/
def lookupW (st : LSt) : Nat × LSt :=
  let (i, st) := witW .index st
  edge1 (.lookup 256 0) rangeTable [i] st

/-! ## Satisfaction, extension, invariant -/

/-- `v` satisfies every edge and every zero check of `st`. -/
def Sat (st : LSt) (v : Assign) : Prop :=
  (∀ e ∈ st.edges, edgeOk e v = true) ∧ (∀ z ∈ st.zeros, v z = Fp61.zero)

/-- `st'` was reached from `st` by appending edges and zero checks. -/
def Ext (st st' : LSt) : Prop :=
  (∃ es, st'.edges = es ++ st.edges) ∧ (∃ zs, st'.zeros = zs ++ st.zeros)

theorem Ext.refl (st : LSt) : Ext st st := ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩

theorem Ext.trans {a b c : LSt} (h₁ : Ext a b) (h₂ : Ext b c) : Ext a c := by
  obtain ⟨⟨e1, he1⟩, ⟨z1, hz1⟩⟩ := h₁
  obtain ⟨⟨e2, he2⟩, ⟨z2, hz2⟩⟩ := h₂
  exact ⟨⟨e2 ++ e1, by rw [he2, he1, List.append_assoc]⟩, ⟨z2 ++ z1, by rw [hz2, hz1, List.append_assoc]⟩⟩

theorem Sat.of_ext {st st' : LSt} {v : Assign} (h : Ext st st') (hs : Sat st' v) : Sat st v := by
  obtain ⟨⟨es, he⟩, ⟨zs, hz⟩⟩ := h
  exact ⟨fun e he' => hs.1 e (by rw [he]; exact List.mem_append_right _ he'),
    fun z hz' => hs.2 z (by rw [hz]; exact List.mem_append_right _ hz')⟩

/-- The shared `1` and the recorded constants are constant edges of the state. -/
def Inv (st : LSt) : Prop :=
  (∀ w, st.one = some w → (⟨.const Fp61.one, [], [], [w]⟩ : Edge) ∈ st.edges) ∧
  (∀ p ∈ st.consts, (⟨.const p.2, [], [], [p.1]⟩ : Edge) ∈ st.edges)

/-- The gate is on: no activity wire, or one whose value is `1`. -/
def On (v : Assign) : Option Nat → Prop
  | none => True
  | some a => v a = Fp61.one

/-- A generator extends its state and keeps the invariant. -/
def Good {α : Type} (g : LSt → α × LSt) : Prop := ∀ st, Inv st → Ext st (g st).2 ∧ Inv (g st).2

theorem Good.bind {α β : Type} {g : LSt → α × LSt} {h : α → LSt → β × LSt} (hg : Good g)
    (hh : ∀ a, Good (h a)) : Good (fun st => h (g st).1 (g st).2) := by
  intro st hi
  obtain ⟨he1, hi1⟩ := hg st hi
  obtain ⟨he2, hi2⟩ := hh (g st).1 (g st).2 hi1
  exact ⟨he1.trans he2, hi2⟩

/-! ## Edge facts -/

theorem edgeOk_const (c : Fp61) (o : Nat) (v : Assign) :
    edgeOk ⟨.const c, [], [], [o]⟩ v = true → v o = c := by
  intro h
  simp only [edgeOk, Op.lookupLen?, polyOk, Op.arity, List.length, List.map] at h
  simpa [portVal_const] using h

theorem edgeOk_add (a b o : Nat) (v : Assign) :
    edgeOk ⟨.add, [], [a, b], [o]⟩ v = true → v o = Fp61.add (v a) (v b) := by
  intro h
  simp only [edgeOk, Op.lookupLen?, polyOk, Op.arity, List.length, List.map] at h
  simpa [portVal_add] using h

theorem edgeOk_mul (a b o : Nat) (v : Assign) :
    edgeOk ⟨.mul, [], [a, b], [o]⟩ v = true → v o = Fp61.mul (v a) (v b) := by
  intro h
  simp only [edgeOk, Op.lookupLen?, polyOk, Op.arity, List.length, List.map] at h
  simpa [portVal_mul] using h

theorem edgeOk_gateIndex (a b o : Nat) (v : Assign) :
    edgeOk ⟨.gateIndex, [], [a, b], [o]⟩ v = true → v o = Fp61.mul (v a) (v b) := by
  intro h
  simp only [edgeOk, Op.lookupLen?, polyOk, Op.arity, List.length, List.map] at h
  rw [show Op.terms .gateIndex [] = Op.terms .mul [] from rfl] at h
  simpa [portVal_mul] using h

theorem edgeOk_scale (c : Fp61) (a o : Nat) (v : Assign) :
    edgeOk ⟨.scale c, [], [a], [o]⟩ v = true → v o = Fp61.mul c (v a) := by
  intro h
  simp only [edgeOk, Op.lookupLen?, polyOk, Op.arity, List.length, List.map] at h
  simpa [portVal_scale] using h

theorem rangeTable_getD (i : Nat) (hi : i < 256) : rangeTable.getD i Fp61.zero = Fp61.ofNat i := by
  simp [rangeTable, List.getD, hi]

theorem edgeOk_lookup (i o : Nat) (v : Assign) :
    edgeOk ⟨.lookup 256 0, rangeTable, [i], [o]⟩ v = true → (v o).val = (v i).val ∧ (v o).val < 256 := by
  intro h
  simp only [edgeOk, Op.lookupLen?, lookupOk, List.length] at h
  have hlen : rangeTable.length = 256 := by simp [rangeTable]
  simp only [hlen, List.getD_cons_zero, Bool.and_eq_true, beq_self_eq_true, decide_eq_true_eq,
    true_and] at h
  obtain ⟨hlt, heq⟩ := h
  rw [rangeTable_getD _ hlt] at heq
  rw [heq]
  have : (Fp61.ofNat (v i).val).val = (v i).val := by
    simp only [Fp61.ofNat, p61_lit]; apply Nat.mod_eq_of_lt; omega
  exact ⟨this, by rw [this]; exact hlt⟩

/-! ## Each primitive extends its state and keeps the invariant -/

theorem edge1_ext (op : Op) (pl : List Fp61) (ins : List Nat) (st : LSt) :
    Ext st (edge1 op pl ins st).2 := ⟨⟨[_], rfl⟩, ⟨[], rfl⟩⟩

theorem edge1_mem (op : Op) (pl : List Fp61) (ins : List Nat) (st : LSt) :
    (⟨op, pl, ins, [(edge1 op pl ins st).1]⟩ : Edge) ∈ (edge1 op pl ins st).2.edges :=
  List.mem_cons_self

theorem edge1_good (op : Op) (pl : List Fp61) (ins : List Nat) : Good (edge1 op pl ins) := by
  intro st hi
  refine ⟨edge1_ext op pl ins st, fun w hw => List.mem_cons_of_mem _ (hi.1 w hw),
    fun p hp => List.mem_cons_of_mem _ (hi.2 p hp)⟩

theorem gateIndexW_ext (act idx : Nat) (st : LSt) :
    Ext st (gateIndexW act idx st).2 := ⟨⟨[_], rfl⟩, ⟨[], rfl⟩⟩

theorem gateIndexW_mem (act idx : Nat) (st : LSt) :
    (⟨.gateIndex, [], [act, idx], [(gateIndexW act idx st).1]⟩ : Edge) ∈ (gateIndexW act idx st).2.edges :=
  List.mem_cons_self

theorem gateIndexW_good (act idx : Nat) : Good (gateIndexW act idx) := by
  intro st hi
  refine ⟨gateIndexW_ext act idx st, fun w hw => List.mem_cons_of_mem _ (hi.1 w hw),
    fun p hp => List.mem_cons_of_mem _ (hi.2 p hp)⟩

theorem witW_good (s : WSort) : Good (witW s) := by
  intro st hi
  exact ⟨⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩, hi⟩

theorem konstW_good (c : Fp61) : Good (konstW c) := by
  intro st hi
  refine ⟨edge1_ext _ _ _ st, (edge1_good _ _ _ st hi).2.1, ?_⟩
  intro p hp
  simp only [konstW] at hp
  rcases List.mem_cons.mp hp with h | h
  · rw [h]; exact edge1_mem _ _ _ st
  · exact (edge1_good _ _ _ st hi).2.2 p h

theorem konstW_val (c : Fp61) (st : LSt) (v : Assign) (hs : Sat (konstW c st).2 v) :
    v (konstW c st).1 = c :=
  edgeOk_const c _ v (hs.1 _ (edge1_mem _ _ _ st))

theorem oneW_good : Good oneW := by
  intro st hi
  unfold oneW
  cases h : st.one with
  | some w => exact ⟨Ext.refl st, hi⟩
  | none =>
    obtain ⟨he, hi'⟩ := konstW_good Fp61.one st hi
    refine ⟨he, ?_, hi'.2⟩
    intro w hw
    simp only [Option.some.injEq] at hw
    rw [← hw]
    exact edge1_mem _ _ _ st

theorem oneW_val (st : LSt) (hi : Inv st) (v : Assign) (hs : Sat (oneW st).2 v) :
    v (oneW st).1 = Fp61.one := by
  unfold oneW at hs ⊢
  cases h : st.one with
  | some w =>
    rw [h] at hs
    exact edgeOk_const _ _ v (hs.1 _ (hi.1 w h))
  | none =>
    rw [h] at hs
    exact konstW_val Fp61.one st v hs

theorem subW_good (a b : Nat) : Good (subW a b) :=
  Good.bind (edge1_good _ _ _) (fun _ => edge1_good _ _ _)

/-- `subW` computes `a - b`, read as integers modulo `p`. -/
theorem subW_val (a b : Nat) (st : LSt) (v : Assign) (hs : Sat (subW a b st).2 v) :
    iv (v (subW a b st).1) = (iv (v a) - iv (v b)) % 2287828610704211969 := by
  let s1 := scaleW (Fp61.neg Fp61.one) b st
  have hs1 : Sat s1.2 v := Sat.of_ext (edge1_ext _ _ _ s1.2) hs
  have h1 : v s1.1 = Fp61.mul (Fp61.neg Fp61.one) (v b) := edgeOk_scale _ _ _ v (hs1.1 _ (edge1_mem _ _ _ st))
  have h2 : v (subW a b st).1 = Fp61.add (v a) (v s1.1) := edgeOk_add _ _ _ v (hs.1 _ (edge1_mem _ _ _ s1.2))
  rw [h2, iv_add, h1, iv_mul, iv_neg, iv_one]
  have := iv_lt (v b); have := iv_nonneg (v b)
  omega

theorem zeroW_good (e : Nat) (act : Option Nat) : Good (fun st => ((), zeroW e act st)) := by
  intro st hi
  cases act with
  | none => exact ⟨⟨⟨[], rfl⟩, ⟨[e], rfl⟩⟩, hi⟩
  | some a =>
    obtain ⟨he, hi'⟩ := edge1_good .mul [] [a, e] st hi
    refine ⟨⟨⟨_, he.1.choose_spec⟩, ⟨[_], rfl⟩⟩, hi'⟩

/-- A zero check forces `expr = 0` when the gate is on. -/
theorem zeroW_val (e : Nat) (act : Option Nat) (st : LSt) (v : Assign) (hs : Sat (zeroW e act st) v)
    (hon : On v act) : v e = Fp61.zero := by
  cases act with
  | none => exact hs.2 e List.mem_cons_self
  | some a =>
    simp only [On] at hon
    have hz := hs.2 _ List.mem_cons_self
    have hm := edgeOk_mul a e _ v (hs.1 _ (edge1_mem .mul [] [a, e] st))
    simp only [edge1] at hm
    rw [hm, hon] at hz
    rw [eq_zero_iff_iv] at hz ⊢
    rw [iv_mul, iv_one] at hz
    have := iv_lt (v e); have := iv_nonneg (v e)
    omega

theorem lookupW_good : Good lookupW := fun st hi =>
  Good.bind (witW_good .index) (fun i => edge1_good (.lookup 256 0) rangeTable [i]) st hi

theorem lookupW_val (st : LSt) (v : Assign) (hs : Sat (lookupW st).2 v) : (v (lookupW st).1).val < 256 :=
  (edgeOk_lookup _ _ v (hs.1 _ (edge1_mem _ _ _ _))).2

/-! ## Boolean, equality, mux -/

theorem fp_mul_eq_zero (a b : Fp61) (h : Fp61.mul a b = Fp61.zero) : a = Fp61.zero ∨ b = Fp61.zero :=
  (LawfulIntegralDomain.mul_eq_zero_iff (R := Fp61) a b).mp h

/-- `Lower::boolean`: a witness `w` with the check `w (w - 1) = 0`. -/
def boolW (act : Option Nat) (st : LSt) : Nat × LSt :=
  let s1 := witW .field st
  let s2 := oneW s1.2
  let s3 := subW s1.1 s2.1 s2.2
  let s4 := mulW s1.1 s3.1 s3.2
  (s1.1, zeroW s4.1 act s4.2)

theorem boolW_good (act : Option Nat) : Good (boolW act) := by
  intro st hi
  obtain ⟨e1, i1⟩ := witW_good .field st hi
  obtain ⟨e2, i2⟩ := oneW_good _ i1
  obtain ⟨e3, i3⟩ := subW_good _ _ _ i2
  obtain ⟨e4, i4⟩ := edge1_good _ _ _ _ i3
  obtain ⟨e5, i5⟩ := zeroW_good _ act _ i4
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans e5))), i5⟩

/-- A boolean witness is `0` or `1` when its gate is on. -/
theorem boolW_sound (act : Option Nat) (st : LSt) (hi : Inv st) (v : Assign)
    (hs : Sat (boolW act st).2 v) (hon : On v act) :
    iv (v (boolW act st).1) = 0 ∨ iv (v (boolW act st).1) = 1 := by
  let s1 := witW .field st
  let s2 := oneW s1.2
  let s3 := subW s1.1 s2.1 s2.2
  let s4 := mulW s1.1 s3.1 s3.2
  have i1 := (witW_good .field st hi).2
  have i2 := (oneW_good s1.2 i1).2
  have i3 := (subW_good s1.1 s2.1 s2.2 i2).2
  have i4 := (edge1_good .mul [] [s1.1, s3.1] s3.2 i3).2
  have hs4 : Sat s4.2 v := Sat.of_ext (zeroW_good s4.1 act s4.2 i4).1 hs
  have hs3 : Sat s3.2 v := Sat.of_ext (edge1_ext .mul [] [s1.1, s3.1] s3.2) hs4
  have hs2 : Sat s2.2 v := Sat.of_ext (subW_good s1.1 s2.1 s2.2 i2).1 hs3
  have hz : v s4.1 = Fp61.zero := zeroW_val s4.1 act s4.2 v hs hon
  have hm : v s4.1 = Fp61.mul (v s1.1) (v s3.1) := edgeOk_mul _ _ _ v (hs4.1 _ (edge1_mem _ _ _ _))
  have hsub := subW_val s1.1 s2.1 s2.2 v hs3
  have hone : v s2.1 = Fp61.one := oneW_val s1.2 i1 v hs2
  rw [hone, iv_one] at hsub
  show iv (v s1.1) = 0 ∨ iv (v s1.1) = 1
  rcases fp_mul_eq_zero _ _ (hm ▸ hz) with h | h
  · left; exact (eq_zero_iff_iv _).mp h
  · right; rw [eq_zero_iff_iv] at h; rw [h] at hsub
    have := iv_lt (v s1.1); have := iv_nonneg (v s1.1); omega

/-- `Lower::eq`: `e = [x = y]` from witnesses `e`, `inv` with `d inv = 1 - e`, `d e = 0`. -/
def eqW (x y : Nat) (act : Option Nat) (st : LSt) : Nat × LSt :=
  let s1 := witW .field st
  let s2 := witW .field s1.2
  let s3 := subW x y s2.2
  let s4 := oneW s3.2
  let s5 := mulW s3.1 s2.1 s4.2
  let s6 := subW s4.1 s1.1 s5.2
  let s7 := subW s5.1 s6.1 s6.2
  let s8 := zeroW s7.1 act s7.2
  let s9 := mulW s3.1 s1.1 s8
  (s1.1, zeroW s9.1 act s9.2)

theorem eqW_good (x y : Nat) (act : Option Nat) : Good (eqW x y act) := by
  intro st hi
  obtain ⟨e1, i1⟩ := witW_good .field st hi
  obtain ⟨e2, i2⟩ := witW_good .field _ i1
  obtain ⟨e3, i3⟩ := subW_good x y _ i2
  obtain ⟨e4, i4⟩ := oneW_good _ i3
  obtain ⟨e5, i5⟩ := edge1_good _ _ _ _ i4
  obtain ⟨e6, i6⟩ := subW_good _ _ _ i5
  obtain ⟨e7, i7⟩ := subW_good _ _ _ i6
  obtain ⟨e8, i8⟩ := zeroW_good _ act _ i7
  obtain ⟨e9, i9⟩ := edge1_good _ _ _ _ i8
  obtain ⟨e10, i10⟩ := zeroW_good _ act _ i9
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans
    (e9.trans e10)))))))), i10⟩

/-- The equality witness is boolean and `1` exactly when `x = y`. -/
theorem eqW_sound (x y : Nat) (act : Option Nat) (st : LSt) (hi : Inv st) (v : Assign)
    (hs : Sat (eqW x y act st).2 v) (hon : On v act) :
    (iv (v (eqW x y act st).1) = 0 ∨ iv (v (eqW x y act st).1) = 1) ∧
    (iv (v (eqW x y act st).1) = 1 ↔ v x = v y) := by
  let s1 := witW .field st
  let s2 := witW .field s1.2
  let s3 := subW x y s2.2
  let s4 := oneW s3.2
  let s5 := mulW s3.1 s2.1 s4.2
  let s6 := subW s4.1 s1.1 s5.2
  let s7 := subW s5.1 s6.1 s6.2
  let s8 := zeroW s7.1 act s7.2
  let s9 := mulW s3.1 s1.1 s8
  have i1 := (witW_good .field st hi).2
  have i2 := (witW_good .field s1.2 i1).2
  have i3 := (subW_good x y s2.2 i2).2
  have i4 := (oneW_good s3.2 i3).2
  have i5 := (edge1_good .mul [] [s3.1, s2.1] s4.2 i4).2
  have i6 := (subW_good s4.1 s1.1 s5.2 i5).2
  have i7 := (subW_good s5.1 s6.1 s6.2 i6).2
  have i8 := (zeroW_good s7.1 act s7.2 i7).2
  have i9 := (edge1_good .mul [] [s3.1, s1.1] s8 i8).2
  have hs9 : Sat s9.2 v := Sat.of_ext (zeroW_good s9.1 act s9.2 i9).1 hs
  have hs8 : Sat s8 v := Sat.of_ext (edge1_ext .mul [] [s3.1, s1.1] s8) hs9
  have hs7 : Sat s7.2 v := Sat.of_ext (zeroW_good s7.1 act s7.2 i7).1 hs8
  have hs6 : Sat s6.2 v := Sat.of_ext (subW_good s5.1 s6.1 s6.2 i6).1 hs7
  have hs5 : Sat s5.2 v := Sat.of_ext (subW_good s4.1 s1.1 s5.2 i5).1 hs6
  have hs4 : Sat s4.2 v := Sat.of_ext (edge1_ext .mul [] [s3.1, s2.1] s4.2) hs5
  have hs3 : Sat s3.2 v := Sat.of_ext (oneW_good s3.2 i3).1 hs4
  have hc2 : v s9.1 = Fp61.zero := zeroW_val s9.1 act s9.2 v hs hon
  have hc1 : v s7.1 = Fp61.zero := zeroW_val s7.1 act s7.2 v hs8 hon
  have hm9 : v s9.1 = Fp61.mul (v s3.1) (v s1.1) := edgeOk_mul _ _ _ v (hs9.1 _ (edge1_mem _ _ _ _))
  have hm5 : v s5.1 = Fp61.mul (v s3.1) (v s2.1) := edgeOk_mul _ _ _ v (hs5.1 _ (edge1_mem _ _ _ _))
  have hd := subW_val x y s2.2 v hs3
  have h6 := subW_val s4.1 s1.1 s5.2 v hs6
  have h7 := subW_val s5.1 s6.1 s6.2 v hs7
  have hone : v s4.1 = Fp61.one := oneW_val s3.2 i3 v hs4
  rw [hone, iv_one] at h6
  rw [eq_zero_iff_iv] at hc1
  rw [hc1, h6] at h7
  show (iv (v s1.1) = 0 ∨ iv (v s1.1) = 1) ∧ (iv (v s1.1) = 1 ↔ v x = v y)
  have he := iv_lt (v s1.1); have he0 := iv_nonneg (v s1.1)
  have hp := iv_lt (v s5.1); have hp0 := iv_nonneg (v s5.1)
  -- `d inv = 1 - e`, i.e. `iv p = (1 - e) mod p`
  have hpe : iv (v s5.1) = (1 - iv (v s1.1)) % 2287828610704211969 := by omega
  by_cases hxy : v x = v y
  · have hd0 : v s3.1 = Fp61.zero := by
      rw [eq_zero_iff_iv, hd, hxy]; simp
    rw [hm5, hd0] at hpe
    have : iv (Fp61.mul Fp61.zero (v s2.1)) = 0 := by rw [iv_mul, iv_zero]; simp
    rw [this] at hpe
    have h1 : iv (v s1.1) = 1 := by omega
    exact ⟨Or.inr h1, ⟨fun _ => hxy, fun _ => h1⟩⟩
  · have hd0 : v s3.1 ≠ Fp61.zero := by
      intro h0; apply hxy; apply Fp61.ext
      rw [eq_zero_iff_iv, hd] at h0
      have := iv_lt (v x); have := iv_nonneg (v x); have := iv_lt (v y); have := iv_nonneg (v y)
      have hxy' : iv (v x) = iv (v y) := by omega
      exact Int.ofNat.inj hxy'
    rw [hm9] at hc2
    rcases fp_mul_eq_zero _ _ hc2 with h | h
    · exact absurd h hd0
    · have h0 : iv (v s1.1) = 0 := (eq_zero_iff_iv _).mp h
      exact ⟨Or.inl h0, ⟨fun h1 => by omega, fun h => absurd h hxy⟩⟩

/-- The `Gamma` merge `nz (t - e) + e`. -/
def muxW (nz t e : Nat) (st : LSt) : Nat × LSt :=
  let s1 := subW t e st
  let s2 := mulW nz s1.1 s1.2
  addW s2.1 e s2.2

theorem muxW_good (nz t e : Nat) : Good (muxW nz t e) := by
  intro st hi
  obtain ⟨e1, i1⟩ := subW_good t e st hi
  obtain ⟨e2, i2⟩ := edge1_good _ _ _ _ i1
  obtain ⟨e3, i3⟩ := edge1_good _ _ _ _ i2
  exact ⟨e1.trans (e2.trans e3), i3⟩

/-- The merge is the taken arm. -/
theorem muxW_sound (nz t e : Nat) (st : LSt) (hi : Inv st) (v : Assign) (hs : Sat (muxW nz t e st).2 v)
    (hnz : iv (v nz) = 0 ∨ iv (v nz) = 1) :
    v (muxW nz t e st).1 = (if iv (v nz) = 1 then v t else v e) := by
  let s1 := subW t e st
  let s2 := mulW nz s1.1 s1.2
  have hs2 : Sat s2.2 v := Sat.of_ext (edge1_ext .add [] [s2.1, e] s2.2) hs
  have hs1 : Sat s1.2 v := Sat.of_ext (edge1_ext .mul [] [nz, s1.1] s1.2) hs2
  have ho : v (muxW nz t e st).1 = Fp61.add (v s2.1) (v e) := edgeOk_add _ _ _ v (hs.1 _ (edge1_mem _ _ _ _))
  have hm : v s2.1 = Fp61.mul (v nz) (v s1.1) := edgeOk_mul _ _ _ v (hs2.1 _ (edge1_mem _ _ _ _))
  have hd := subW_val t e st v hs1
  rw [ho]
  apply Fp61.ext
  have h1 := iv_lt (v t); have h2 := iv_nonneg (v t); have h3 := iv_lt (v e); have h4 := iv_nonneg (v e)
  have hgoal : iv (Fp61.add (v s2.1) (v e)) = iv (if iv (v nz) = 1 then v t else v e) := by
    rw [iv_add, hm, iv_mul, hd]
    rcases hnz with h | h
    · rw [h, if_neg (by decide)]; omega
    · rw [h, if_pos rfl]; omega
  exact Int.ofNat.inj hgoal

/-! ## Range checks: 8-bit limbs read through the table -/

/-- The top-limb check of `Lower::alloc_ranged`: for a limb of `k < 8` bits, `limb + 2^8 - 2^k`
is read through the table too. -/
def topCheck (k : Nat) (act : Option Nat) (limb : Nat) (st : LSt) : LSt :=
  if k < 8 then
    let s2 := lookupW st
    let s3 := konstW (Fp61.ofNat (256 - 2 ^ k)) s2.2
    let s4 := addW limb s3.1 s3.2
    let s5 := subW s2.1 s4.1 s4.2
    zeroW s5.1 act s5.2
  else st

/-- The limb's place value: `limb` for limb `0`, `2^(8 i) limb` after. -/
def termW (i limb : Nat) (st : LSt) : Nat × LSt :=
  if i = 0 then (limb, st) else scaleW (Fp61.ofNat (2 ^ (8 * i))) limb st

/-- The running sum. -/
def accW (acc : Option Nat) (t : Nat) (st : LSt) : Nat × LSt :=
  match acc with
  | none => (t, st)
  | some a => addW a t st

/-- Limb `i` of a `bits`-bit range check, added to the running sum. -/
def rangeStep (bits : Nat) (act : Option Nat) (i : Nat) (acc : Option Nat) (st : LSt) : Nat × LSt :=
  let s1 := lookupW st
  let s2 := topCheck (bits - 8 * i) act s1.1 s1.2
  let s3 := termW i s1.1 s2
  accW acc s3.1 s3.2

def rangeGo (bits : Nat) (act : Option Nat) : Nat → Nat → Option Nat → LSt → Option Nat × LSt
  | _, 0, acc, st => (acc, st)
  | i, n + 1, acc, st =>
    let s := rangeStep bits act i acc st
    rangeGo bits act (i + 1) n (some s.1) s.2

/-- `Lower::alloc_ranged`: a fresh value `< 2^bits` as `ceil(bits / 8)` table-read limbs. -/
def allocRanged (bits : Nat) (act : Option Nat) (st : LSt) : Nat × LSt :=
  if bits = 0 then konstW Fp61.zero st
  else
    let r := rangeGo bits act 0 ((bits + 7) / 8) none st
    (r.1.getD 0, r.2)

theorem topCheck_good (k : Nat) (act : Option Nat) (limb : Nat) : Good (fun st => ((), topCheck k act limb st)) := by
  intro st hi
  unfold topCheck
  split
  · obtain ⟨e2, i2⟩ := lookupW_good st hi
    obtain ⟨e3, i3⟩ := konstW_good (Fp61.ofNat (256 - 2 ^ k)) _ i2
    obtain ⟨e4, i4⟩ := edge1_good .add [] [limb, (konstW (Fp61.ofNat (256 - 2 ^ k)) (lookupW st).2).1] _ i3
    obtain ⟨e5, i5⟩ := subW_good _ _ _ i4
    obtain ⟨e6, i6⟩ := zeroW_good _ act _ i5
    exact ⟨e2.trans (e3.trans (e4.trans (e5.trans e6))), i6⟩
  · exact ⟨Ext.refl st, hi⟩

theorem topCheck_sound (k : Nat) (act : Option Nat) (limb : Nat) (st : LSt) (hi : Inv st) (v : Assign)
    (hs : Sat (topCheck k act limb st) v) (hon : On v act) (hl : (v limb).val < 256) :
    (v limb).val < 2 ^ (min 8 k) := by
  unfold topCheck at hs
  split at hs
  · rename_i hk
    let s2 := lookupW st
    let s3 := konstW (Fp61.ofNat (256 - 2 ^ k)) s2.2
    let s4 := addW limb s3.1 s3.2
    let s5 := subW s2.1 s4.1 s4.2
    have i2 := (lookupW_good st hi).2
    have i3 := (konstW_good (Fp61.ofNat (256 - 2 ^ k)) s2.2 i2).2
    have i4 := (edge1_good .add [] [limb, s3.1] s3.2 i3).2
    have i5 := (subW_good s2.1 s4.1 s4.2 i4).2
    have hs5 : Sat s5.2 v := Sat.of_ext (zeroW_good s5.1 act s5.2 i5).1 hs
    have hs4 : Sat s4.2 v := Sat.of_ext (subW_good s2.1 s4.1 s4.2 i4).1 hs5
    have hs3 : Sat s3.2 v := Sat.of_ext (edge1_ext .add [] [limb, s3.1] s3.2) hs4
    have hs2 : Sat s2.2 v := Sat.of_ext (konstW_good _ s2.2 i2).1 hs3
    have hz := zeroW_val s5.1 act s5.2 v hs hon
    have hd := subW_val s2.1 s4.1 s4.2 v hs5
    have ha : v s4.1 = Fp61.add (v limb) (v s3.1) := edgeOk_add _ _ _ v (hs4.1 _ (edge1_mem _ _ _ _))
    have hc : v s3.1 = Fp61.ofNat (256 - 2 ^ k) := konstW_val _ s2.2 v hs3
    have hsh : (v s2.1).val < 256 := lookupW_val st v hs2
    have hpk : 2 ^ k ≤ 128 := by
      have : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have hpk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [eq_zero_iff_iv] at hz
    rw [hz, ha, iv_add, hc, iv_ofNat _ (by omega)] at hd
    have hmin : min 8 k = k := by omega
    rw [hmin]
    simp only [iv] at hd hsh ⊢
    have := (v s2.1).isLt; rw [p61_lit] at this
    omega
  · rename_i hk
    have : min 8 k = 8 := by omega
    rw [this]; simpa using hl

theorem termW_good (i limb : Nat) : Good (termW i limb) := by
  intro st hi; unfold termW; split
  · exact ⟨Ext.refl st, hi⟩
  · exact edge1_good _ _ _ st hi

theorem termW_val (i limb : Nat) (st : LSt) (v : Assign) (hs : Sat (termW i limb st).2 v) (hi8 : 8 * i ≤ 56) :
    (v (termW i limb st).1).val = (2 ^ (8 * i) * (v limb).val) % p61 := by
  unfold termW at hs ⊢
  split
  · rename_i h0; subst h0; simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
    exact (Nat.mod_eq_of_lt (v limb).isLt).symm
  · rename_i h0
    rw [if_neg h0] at hs
    simp only [scaleW] at hs ⊢
    have := edgeOk_scale _ _ _ v (hs.1 _ (edge1_mem _ _ _ st))
    rw [this, Fp61.mul_val]
    have hp : 2 ^ (8 * i) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hi8
    have : (Fp61.ofNat (2 ^ (8 * i))).val = 2 ^ (8 * i) := by
      simp only [Fp61.ofNat, p61_lit]; apply Nat.mod_eq_of_lt
      have : (2:Nat) ^ 56 = 72057594037927936 := by decide
      omega
    rw [this]

theorem accW_good (acc : Option Nat) (t : Nat) : Good (accW acc t) := by
  intro st hi; unfold accW; split
  · exact ⟨Ext.refl st, hi⟩
  · exact edge1_good _ _ _ st hi

theorem rangeStep_good (bits : Nat) (act : Option Nat) (i : Nat) (acc : Option Nat) :
    Good (rangeStep bits act i acc) := by
  intro st hi
  obtain ⟨e1, i1⟩ := lookupW_good st hi
  obtain ⟨e2, i2⟩ := topCheck_good (bits - 8 * i) act (lookupW st).1 _ i1
  obtain ⟨e3, i3⟩ := termW_good i (lookupW st).1 _ i2
  obtain ⟨e4, i4⟩ := accW_good acc _ _ i3
  exact ⟨e1.trans (e2.trans (e3.trans e4)), i4⟩

/-- The running sum of the limbs read so far. -/
def AccOk (bits : Nat) (v : Assign) (i : Nat) : Option Nat → Prop
  | none => i = 0
  | some a => (v a).val < 2 ^ (min bits (8 * i))

theorem rangeStep_sound (bits : Nat) (act : Option Nat) (i : Nat) (acc : Option Nat) (st : LSt) (hi : Inv st)
    (v : Assign) (hs : Sat (rangeStep bits act i acc st).2 v) (hon : On v act) (hb : bits ≤ 59)
    (hib : 8 * i < bits) (hacc : AccOk bits v i acc) :
    AccOk bits v (i + 1) (some (rangeStep bits act i acc st).1) := by
  let s1 := lookupW st
  let s2 := topCheck (bits - 8 * i) act s1.1 s1.2
  let s3 := termW i s1.1 s2
  have i1 := (lookupW_good st hi).2
  have i2 := (topCheck_good (bits - 8 * i) act s1.1 s1.2 i1).2
  have i3 := (termW_good i s1.1 s2 i2).2
  have hs3 : Sat s3.2 v := Sat.of_ext (accW_good acc s3.1 s3.2 i3).1 hs
  have hs2 : Sat s2 v := Sat.of_ext (termW_good i s1.1 s2 i2).1 hs3
  have hs1 : Sat s1.2 v := Sat.of_ext (topCheck_good (bits - 8 * i) act s1.1 s1.2 i1).1 hs2
  have hl256 := lookupW_val st v hs1
  have hl := topCheck_sound (bits - 8 * i) act s1.1 s1.2 i1 v hs2 hon hl256
  have ht : (v s3.1).val = (2 ^ (8 * i) * (v s1.1).val) % p61 := termW_val i s1.1 s2 v hs3 (by omega)
  -- place values
  obtain ⟨m, hm_def⟩ : ∃ m, m = min 8 (bits - 8 * i) := ⟨_, rfl⟩
  rw [← hm_def] at hl
  have hm : min bits (8 * (i + 1)) = 8 * i + m := by omega
  have hX : 2 ^ (8 * i + m) = 2 ^ (8 * i) * 2 ^ m := Nat.pow_add 2 (8 * i) m
  have hXm : 2 ^ (8 * i) * (v s1.1).val + 2 ^ (8 * i) ≤ 2 ^ (8 * i) * 2 ^ m := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl
  have hcap : 2 ^ (8 * i + m) ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 1 ≤ 2 ^ (8 * i) := Nat.one_le_two_pow
  have htv : (v s3.1).val = 2 ^ (8 * i) * (v s1.1).val := by
    rw [ht, p61_lit]; apply Nat.mod_eq_of_lt; rw [p61_lit] at *; omega
  show (v (accW acc s3.1 s3.2).1).val < 2 ^ (min bits (8 * (i + 1)))
  rw [hm, hX]
  unfold accW
  cases acc with
  | none =>
    simp only [AccOk] at hacc; subst hacc
    show (v s3.1).val < _
    rw [htv]; omega
  | some a =>
    simp only [AccOk] at hacc
    have hmin : min bits (8 * i) = 8 * i := by omega
    rw [hmin] at hacc
    have hadd := edgeOk_add a s3.1 _ v (hs.1 _ (edge1_mem .add [] [a, s3.1] s3.2))
    show (v (edge1 .add [] [a, s3.1] s3.2).1).val < _
    rw [hadd, Fp61.add_val, htv, p61_lit]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem rangeGo_good (bits : Nat) (act : Option Nat) : ∀ (n i : Nat) (acc : Option Nat),
    Good (rangeGo bits act i n acc)
  | 0, _, _ => fun st hi => ⟨Ext.refl st, hi⟩
  | n + 1, i, acc => fun st hi => by
    obtain ⟨e1, i1⟩ := rangeStep_good bits act i acc st hi
    obtain ⟨e2, i2⟩ := rangeGo_good bits act n (i + 1) _ _ i1
    exact ⟨e1.trans e2, i2⟩

theorem rangeGo_sound (bits : Nat) (act : Option Nat) (v : Assign) (hon : On v act) (hb : bits ≤ 59) :
    ∀ (n i : Nat) (acc : Option Nat) (st : LSt), Inv st → Sat (rangeGo bits act i n acc st).2 v →
      8 * (i + n) ≥ bits → (n = 0 ∨ 8 * (i + n) < bits + 8) → AccOk bits v i acc →
      AccOk bits v (i + n) (rangeGo bits act i n acc st).1
  | 0, i, acc, st, _, _, _, _, hacc => by simpa [rangeGo] using hacc
  | n + 1, i, acc, st, hi, hs, h1, h2, hacc => by
    have i1 := (rangeStep_good bits act i acc st hi).2
    have hs1 := Sat.of_ext (rangeGo_good bits act n (i + 1) _ _ i1).1 hs
    have hstep := rangeStep_sound bits act i acc st hi v hs1 hon hb (by omega) hacc
    have := rangeGo_sound bits act v hon hb n (i + 1) _ _ i1 hs (by omega) (by omega) hstep
    simpa [rangeGo, Nat.add_assoc, Nat.add_comm 1 n] using this

theorem allocRanged_good (bits : Nat) (act : Option Nat) : Good (allocRanged bits act) := by
  intro st hi; unfold allocRanged; split
  · exact konstW_good _ st hi
  · exact rangeGo_good bits act _ 0 none st hi

/-- **Range.** The value of `allocRanged bits` is `< 2^bits` when its gate is on. -/
theorem allocRanged_sound (bits : Nat) (act : Option Nat) (st : LSt) (hi : Inv st) (v : Assign)
    (hs : Sat (allocRanged bits act st).2 v) (hon : On v act) (hb : bits ≤ 59) :
    (v (allocRanged bits act st).1).val < 2 ^ bits := by
  unfold allocRanged at hs ⊢
  split
  · rename_i h0; rw [if_pos h0] at hs; subst h0
    rw [konstW_val _ st v hs]; decide
  · rename_i h0; rw [if_neg h0] at hs
    have := rangeGo_sound bits act v hon hb ((bits + 7) / 8) 0 none st hi hs (by omega) (by omega) rfl
    simp only [Nat.zero_add] at this
    cases h : (rangeGo bits act 0 ((bits + 7) / 8) none st).1 with
    | none => rw [h] at this; simp only [AccOk] at this; omega
    | some a =>
      rw [h] at this; simp only [AccOk] at this
      have hmin : min bits (8 * ((bits + 7) / 8)) = bits := by omega
      rw [hmin] at this
      show (v ((rangeGo bits act 0 ((bits + 7) / 8) none st).1.getD 0)).val < 2 ^ bits
      rw [h]; exact this

/-- `Lower::check_range`: `x - w = 0` for a fresh `w < 2^bits`. -/
def checkRange (x bits : Nat) (act : Option Nat) (st : LSt) : LSt :=
  let s1 := allocRanged bits act st
  let s2 := subW x s1.1 s1.2
  zeroW s2.1 act s2.2

theorem checkRange_good (x bits : Nat) (act : Option Nat) : Good (fun st => ((), checkRange x bits act st)) := by
  intro st hi
  obtain ⟨e1, i1⟩ := allocRanged_good bits act st hi
  obtain ⟨e2, i2⟩ := subW_good x _ _ i1
  obtain ⟨e3, i3⟩ := zeroW_good _ act _ i2
  exact ⟨e1.trans (e2.trans e3), i3⟩

theorem checkRange_sound (x bits : Nat) (act : Option Nat) (st : LSt) (hi : Inv st) (v : Assign)
    (hs : Sat (checkRange x bits act st) v) (hon : On v act) (hb : bits ≤ 59) : (v x).val < 2 ^ bits := by
  let s1 := allocRanged bits act st
  let s2 := subW x s1.1 s1.2
  have i1 := (allocRanged_good bits act st hi).2
  have hs2 : Sat s2.2 v := Sat.of_ext (zeroW_good s2.1 act s2.2 (subW_good x s1.1 s1.2 i1).2).1 hs
  have hs1 : Sat s1.2 v := Sat.of_ext (subW_good x s1.1 s1.2 i1).1 hs2
  have hr : (v s1.1).val < 2 ^ bits := allocRanged_sound bits act st hi v hs1 hon hb
  have hz := zeroW_val s2.1 act s2.2 v hs hon
  have hd := subW_val x s1.1 s1.2 v hs2
  rw [eq_zero_iff_iv] at hz; rw [hz] at hd
  have := iv_lt (v x); have := iv_lt (v s1.1); have := iv_nonneg (v x); have := iv_nonneg (v s1.1)
  have he : iv (v x) = iv (v s1.1) := by omega
  have : (v x).val = (v s1.1).val := Int.ofNat.inj he
  omega

/-! ## Comparison, split, division -/

/-- `Lower::ltu`: `c = [x < y]` from a boolean `c` and a gap `d < 2^w` with
`(x - y - d) + c (2 y - 2 x - 1) = 0`. -/
def ltuW (x y w : Nat) (act : Option Nat) (st : LSt) : Nat × LSt :=
  let s1 := boolW act st
  let s2 := allocRanged w act s1.2
  let s3 := subW x y s2.2
  let s4 := subW s3.1 s2.1 s3.2
  let s5 := scaleW (Fp61.ofNat 2) y s4.2
  let s6 := scaleW (Fp61.ofNat 2) x s5.2
  let s7 := oneW s6.2
  let s8 := subW s5.1 s6.1 s7.2
  let s9 := subW s8.1 s7.1 s8.2
  let s10 := mulW s1.1 s9.1 s9.2
  let s11 := addW s4.1 s10.1 s10.2
  (s1.1, zeroW s11.1 act s11.2)

theorem ltuW_good (x y w : Nat) (act : Option Nat) : Good (ltuW x y w act) := by
  intro st hi
  let s1 := boolW act st
  let s2 := allocRanged w act s1.2
  let s3 := subW x y s2.2
  let s4 := subW s3.1 s2.1 s3.2
  let s5 := scaleW (Fp61.ofNat 2) y s4.2
  let s6 := scaleW (Fp61.ofNat 2) x s5.2
  let s7 := oneW s6.2
  let s8 := subW s5.1 s6.1 s7.2
  let s9 := subW s8.1 s7.1 s8.2
  let s10 := mulW s1.1 s9.1 s9.2
  let s11 := addW s4.1 s10.1 s10.2
  obtain ⟨e1, i1⟩ := boolW_good act st hi
  obtain ⟨e2, i2⟩ := allocRanged_good w act s1.2 i1
  obtain ⟨e3, i3⟩ := subW_good x y s2.2 i2
  obtain ⟨e4, i4⟩ := subW_good s3.1 s2.1 s3.2 i3
  obtain ⟨e5, i5⟩ := edge1_good (.scale (Fp61.ofNat 2)) [] [y] s4.2 i4
  obtain ⟨e6, i6⟩ := edge1_good (.scale (Fp61.ofNat 2)) [] [x] s5.2 i5
  obtain ⟨e7, i7⟩ := oneW_good s6.2 i6
  obtain ⟨e8, i8⟩ := subW_good s5.1 s6.1 s7.2 i7
  obtain ⟨e9, i9⟩ := subW_good s8.1 s7.1 s8.2 i8
  obtain ⟨e10, i10⟩ := edge1_good .mul [] [s1.1, s9.1] s9.2 i9
  obtain ⟨e11, i11⟩ := edge1_good .add [] [s4.1, s10.1] s10.2 i10
  obtain ⟨e12, i12⟩ := zeroW_good s11.1 act s11.2 i11
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans
    (e10.trans (e11.trans e12)))))))))), i12⟩

/-- **Unsigned comparison.** On `x, y < 2^w` (`w ≤ 59`), the result is boolean and `1` exactly
when `x < y`. -/
theorem ltuW_sound (x y w : Nat) (act : Option Nat) (st : LSt) (hi : Inv st) (v : Assign)
    (hs : Sat (ltuW x y w act st).2 v) (hon : On v act) (hw : w ≤ 59)
    (hx : (v x).val < 2 ^ w) (hy : (v y).val < 2 ^ w) :
    (iv (v (ltuW x y w act st).1) = 0 ∨ iv (v (ltuW x y w act st).1) = 1) ∧
    (iv (v (ltuW x y w act st).1) = 1 ↔ (v x).val < (v y).val) := by
  let s1 := boolW act st
  let s2 := allocRanged w act s1.2
  let s3 := subW x y s2.2
  let s4 := subW s3.1 s2.1 s3.2
  let s5 := scaleW (Fp61.ofNat 2) y s4.2
  let s6 := scaleW (Fp61.ofNat 2) x s5.2
  let s7 := oneW s6.2
  let s8 := subW s5.1 s6.1 s7.2
  let s9 := subW s8.1 s7.1 s8.2
  let s10 := mulW s1.1 s9.1 s9.2
  let s11 := addW s4.1 s10.1 s10.2
  have i1 := (boolW_good act st hi).2
  have i2 := (allocRanged_good w act s1.2 i1).2
  have i3 := (subW_good x y s2.2 i2).2
  have i4 := (subW_good s3.1 s2.1 s3.2 i3).2
  have i5 := (edge1_good (.scale (Fp61.ofNat 2)) [] [y] s4.2 i4).2
  have i6 := (edge1_good (.scale (Fp61.ofNat 2)) [] [x] s5.2 i5).2
  have i7 := (oneW_good s6.2 i6).2
  have i8 := (subW_good s5.1 s6.1 s7.2 i7).2
  have i9 := (subW_good s8.1 s7.1 s8.2 i8).2
  have i10 := (edge1_good .mul [] [s1.1, s9.1] s9.2 i9).2
  have hs11 : Sat s11.2 v := Sat.of_ext (zeroW_good s11.1 act s11.2 (edge1_good .add [] [s4.1, s10.1] s10.2 i10).2).1 hs
  have hs10 : Sat s10.2 v := Sat.of_ext (edge1_ext .add [] [s4.1, s10.1] s10.2) hs11
  have hs9 : Sat s9.2 v := Sat.of_ext (edge1_ext .mul [] [s1.1, s9.1] s9.2) hs10
  have hs8 : Sat s8.2 v := Sat.of_ext (subW_good s8.1 s7.1 s8.2 i8).1 hs9
  have hs7 : Sat s7.2 v := Sat.of_ext (subW_good s5.1 s6.1 s7.2 i7).1 hs8
  have hs6 : Sat s6.2 v := Sat.of_ext (oneW_good s6.2 i6).1 hs7
  have hs5 : Sat s5.2 v := Sat.of_ext (edge1_ext (.scale (Fp61.ofNat 2)) [] [x] s5.2) hs6
  have hs4 : Sat s4.2 v := Sat.of_ext (edge1_ext (.scale (Fp61.ofNat 2)) [] [y] s4.2) hs5
  have hs3 : Sat s3.2 v := Sat.of_ext (subW_good s3.1 s2.1 s3.2 i3).1 hs4
  have hs2 : Sat s2.2 v := Sat.of_ext (subW_good x y s2.2 i2).1 hs3
  have hs1 : Sat s1.2 v := Sat.of_ext (allocRanged_good w act s1.2 i1).1 hs2
  have hc : iv (v s1.1) = 0 ∨ iv (v s1.1) = 1 := boolW_sound act st hi v hs1 hon
  have hd : (v s2.1).val < 2 ^ w := allocRanged_sound w act s1.2 i1 v hs2 hon hw
  have hz := zeroW_val s11.1 act s11.2 v hs hon
  have h11 : v s11.1 = Fp61.add (v s4.1) (v s10.1) := edgeOk_add _ _ _ v (hs11.1 _ (edge1_mem _ _ _ _))
  have h10 : v s10.1 = Fp61.mul (v s1.1) (v s9.1) := edgeOk_mul _ _ _ v (hs10.1 _ (edge1_mem _ _ _ _))
  have h6 : v s6.1 = Fp61.mul (Fp61.ofNat 2) (v x) := edgeOk_scale _ _ _ v (hs6.1 _ (edge1_mem _ _ _ _))
  have h5 : v s5.1 = Fp61.mul (Fp61.ofNat 2) (v y) := edgeOk_scale _ _ _ v (hs5.1 _ (edge1_mem _ _ _ _))
  have h3 := subW_val x y s2.2 v hs3
  have h4 := subW_val s3.1 s2.1 s3.2 v hs4
  have h8 := subW_val s5.1 s6.1 s7.2 v hs8
  have h9 := subW_val s8.1 s7.1 s8.2 v hs9
  have hone : v s7.1 = Fp61.one := oneW_val s6.2 i6 v hs7
  rw [eq_zero_iff_iv, h11, iv_add, h4, h3, h10, iv_mul, h9, h8, hone, h5, h6, iv_mul, iv_mul,
    iv_ofNat 2 (by decide), iv_one] at hz
  simp only [emod_l_add, emod_r_add, emod_l_mul, emod_r_mul, emod_l_sub, emod_r_sub] at hz
  show (iv (v s1.1) = 0 ∨ iv (v s1.1) = 1) ∧ (iv (v s1.1) = 1 ↔ (v x).val < (v y).val)
  have hp : 2 ^ w ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) hw
  have := pow59
  simp only [iv] at hz hc ⊢
  refine ⟨hc, ?_⟩
  rcases hc with h | h <;> rw [h] at hz <;> omega

/-- `Lower::split` for `k < b`: `x = q 2^k + r` with `q < 2^(b - k)` and `r < 2^k`. -/
def splitW (x b k : Nat) (act : Option Nat) (st : LSt) : (Nat × Nat) × LSt :=
  let s1 := allocRanged (b - k) act st
  let s2 := allocRanged k act s1.2
  let s3 := scaleW (Fp61.ofNat (2 ^ k)) s1.1 s2.2
  let s4 := addW s3.1 s2.1 s3.2
  let s5 := subW x s4.1 s4.2
  ((s1.1, s2.1), zeroW s5.1 act s5.2)

theorem splitW_good (x b k : Nat) (act : Option Nat) : Good (splitW x b k act) := by
  intro st hi
  let s1 := allocRanged (b - k) act st
  let s2 := allocRanged k act s1.2
  let s3 := scaleW (Fp61.ofNat (2 ^ k)) s1.1 s2.2
  let s4 := addW s3.1 s2.1 s3.2
  let s5 := subW x s4.1 s4.2
  obtain ⟨e1, i1⟩ := allocRanged_good (b - k) act st hi
  obtain ⟨e2, i2⟩ := allocRanged_good k act s1.2 i1
  obtain ⟨e3, i3⟩ := edge1_good (.scale (Fp61.ofNat (2 ^ k))) [] [s1.1] s2.2 i2
  obtain ⟨e4, i4⟩ := edge1_good .add [] [s3.1, s2.1] s3.2 i3
  obtain ⟨e5, i5⟩ := subW_good x s4.1 s4.2 i4
  obtain ⟨e6, i6⟩ := zeroW_good s5.1 act s5.2 i5
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), i6⟩

/-- **Split.** For `k < b ≤ 59`: `x = q 2^k + r`, so `q = x / 2^k` and `r = x % 2^k`, and
`q < 2^(b - k)`. -/
theorem splitW_sound (x b k : Nat) (act : Option Nat) (st : LSt) (hi : Inv st) (v : Assign)
    (hs : Sat (splitW x b k act st).2 v) (hon : On v act) (hb : b ≤ 59) (hk : k < b) :
    (v (splitW x b k act st).1.1).val = (v x).val / 2 ^ k ∧
    (v (splitW x b k act st).1.2).val = (v x).val % 2 ^ k ∧
    (v (splitW x b k act st).1.1).val < 2 ^ (b - k) := by
  let s1 := allocRanged (b - k) act st
  let s2 := allocRanged k act s1.2
  let s3 := scaleW (Fp61.ofNat (2 ^ k)) s1.1 s2.2
  let s4 := addW s3.1 s2.1 s3.2
  let s5 := subW x s4.1 s4.2
  have i1 := (allocRanged_good (b - k) act st hi).2
  have i2 := (allocRanged_good k act s1.2 i1).2
  have i3 := (edge1_good (.scale (Fp61.ofNat (2 ^ k))) [] [s1.1] s2.2 i2).2
  have i4 := (edge1_good .add [] [s3.1, s2.1] s3.2 i3).2
  have hs5 : Sat s5.2 v := Sat.of_ext (zeroW_good s5.1 act s5.2 (subW_good x s4.1 s4.2 i4).2).1 hs
  have hs4 : Sat s4.2 v := Sat.of_ext (subW_good x s4.1 s4.2 i4).1 hs5
  have hs3 : Sat s3.2 v := Sat.of_ext (edge1_ext .add [] [s3.1, s2.1] s3.2) hs4
  have hs2 : Sat s2.2 v := Sat.of_ext (edge1_ext (.scale (Fp61.ofNat (2 ^ k))) [] [s1.1] s2.2) hs3
  have hs1 : Sat s1.2 v := Sat.of_ext (allocRanged_good k act s1.2 i1).1 hs2
  have hq : (v s1.1).val < 2 ^ (b - k) := allocRanged_sound (b - k) act st hi v hs1 hon (by omega)
  have hr : (v s2.1).val < 2 ^ k := allocRanged_sound k act s1.2 i1 v hs2 hon (by omega)
  have hz := zeroW_val s5.1 act s5.2 v hs hon
  have h5 := subW_val x s4.1 s4.2 v hs5
  have h4 : v s4.1 = Fp61.add (v s3.1) (v s2.1) := edgeOk_add _ _ _ v (hs4.1 _ (edge1_mem _ _ _ _))
  have h3 : v s3.1 = Fp61.mul (Fp61.ofNat (2 ^ k)) (v s1.1) := edgeOk_scale _ _ _ v (hs3.1 _ (edge1_mem _ _ _ _))
  have hK : 2 ^ k * 2 ^ (b - k) = 2 ^ b := by rw [← Nat.pow_add]; congr 1; omega
  have hKb : 2 ^ b ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) hb
  have hk59 : 2 ^ k < 2287828610704211969 := by
    have : 2 ^ k ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) (by omega)
    have := pow59; omega
  have hqK : 2 ^ k * (v s1.1).val + 2 ^ k ≤ 2 ^ k * 2 ^ (b - k) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq
  have h3' : iv (v s3.1) = ((2 ^ k * (v s1.1).val : Nat) : Int) % 2287828610704211969 := by
    rw [h3, iv_mul, iv_ofNat _ hk59]; push_cast; rfl
  rw [eq_zero_iff_iv, h5, h4, iv_add, h3'] at hz
  have := pow59
  have hxl := (v x).isLt; rw [p61_lit] at hxl
  have hrl := (v s2.1).isLt
  simp only [emod_l_add, emod_r_add, emod_l_mul, emod_r_mul, emod_l_sub, emod_r_sub] at hz
  simp only [iv] at hz
  have hxe : (v x).val = 2 ^ k * (v s1.1).val + (v s2.1).val := by
    generalize 2 ^ k * (v s1.1).val = PQ at hz hqK ⊢
    omega
  have hu := (Nat.div_mod_unique (b := 2 ^ k) (a := (v x).val) (d := (v s1.1).val) (c := (v s2.1).val)
    Nat.one_le_two_pow).mpr ⟨by rw [hxe]; omega, hr⟩
  exact ⟨hu.1.symm, hu.2.symm, hq⟩

/-- `Lower::divrem` for widths fixed by the caller: `x = q d + r` and `d - 1 = r + g`, with
`q < 2^bq`, `r < 2^br`, `g < 2^bd`. -/
def divremW (x d bq br bd : Nat) (act : Option Nat) (st : LSt) : (Nat × Nat) × LSt :=
  let s1 := allocRanged bq act st
  let s2 := allocRanged br act s1.2
  let s3 := allocRanged bd act s2.2
  let s4 := mulW s1.1 d s3.2
  let s5 := addW s4.1 s2.1 s4.2
  let s6 := subW x s5.1 s5.2
  let s7 := zeroW s6.1 act s6.2
  let s8 := oneW s7
  let s9 := subW d s8.1 s8.2
  let s10 := addW s2.1 s3.1 s9.2
  let s11 := subW s9.1 s10.1 s10.2
  ((s1.1, s2.1), zeroW s11.1 act s11.2)

theorem divremW_good (x d bq br bd : Nat) (act : Option Nat) : Good (divremW x d bq br bd act) := by
  intro st hi
  let s1 := allocRanged bq act st
  let s2 := allocRanged br act s1.2
  let s3 := allocRanged bd act s2.2
  let s4 := mulW s1.1 d s3.2
  let s5 := addW s4.1 s2.1 s4.2
  let s6 := subW x s5.1 s5.2
  let s7 := zeroW s6.1 act s6.2
  let s8 := oneW s7
  let s9 := subW d s8.1 s8.2
  let s10 := addW s2.1 s3.1 s9.2
  let s11 := subW s9.1 s10.1 s10.2
  obtain ⟨e1, i1⟩ := allocRanged_good bq act st hi
  obtain ⟨e2, i2⟩ := allocRanged_good br act s1.2 i1
  obtain ⟨e3, i3⟩ := allocRanged_good bd act s2.2 i2
  obtain ⟨e4, i4⟩ := edge1_good .mul [] [s1.1, d] s3.2 i3
  obtain ⟨e5, i5⟩ := edge1_good .add [] [s4.1, s2.1] s4.2 i4
  obtain ⟨e6, i6⟩ := subW_good x s5.1 s5.2 i5
  obtain ⟨e7, i7⟩ := zeroW_good s6.1 act s6.2 i6
  obtain ⟨e8, i8⟩ := oneW_good s7 i7
  obtain ⟨e9, i9⟩ := subW_good d s8.1 s8.2 i8
  obtain ⟨e10, i10⟩ := edge1_good .add [] [s2.1, s3.1] s9.2 i9
  obtain ⟨e11, i11⟩ := subW_good s9.1 s10.1 s10.2 i10
  obtain ⟨e12, i12⟩ := zeroW_good s11.1 act s11.2 i11
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans
    (e10.trans (e11.trans e12)))))))))), i12⟩

/-- **Euclidean division.** With `x < 2^59`, `d < 2^bd` and `bq + bd ≤ 59` (`br ≤ 59`): the
divisor is nonzero, `q = x / d` and `r = x % d`. -/
theorem divremW_sound (x d bq br bd : Nat) (act : Option Nat) (st : LSt) (hi : Inv st) (v : Assign)
    (hs : Sat (divremW x d bq br bd act st).2 v) (hon : On v act)
    (hqd : bq + bd ≤ 59) (hbr : br ≤ 59) (hx : (v x).val < 2 ^ 59) (hd : (v d).val < 2 ^ bd) :
    0 < (v d).val ∧
    (v (divremW x d bq br bd act st).1.1).val = (v x).val / (v d).val ∧
    (v (divremW x d bq br bd act st).1.2).val = (v x).val % (v d).val := by
  let s1 := allocRanged bq act st
  let s2 := allocRanged br act s1.2
  let s3 := allocRanged bd act s2.2
  let s4 := mulW s1.1 d s3.2
  let s5 := addW s4.1 s2.1 s4.2
  let s6 := subW x s5.1 s5.2
  let s7 := zeroW s6.1 act s6.2
  let s8 := oneW s7
  let s9 := subW d s8.1 s8.2
  let s10 := addW s2.1 s3.1 s9.2
  let s11 := subW s9.1 s10.1 s10.2
  have i1 := (allocRanged_good bq act st hi).2
  have i2 := (allocRanged_good br act s1.2 i1).2
  have i3 := (allocRanged_good bd act s2.2 i2).2
  have i4 := (edge1_good .mul [] [s1.1, d] s3.2 i3).2
  have i5 := (edge1_good .add [] [s4.1, s2.1] s4.2 i4).2
  have i6 := (subW_good x s5.1 s5.2 i5).2
  have i7 := (zeroW_good s6.1 act s6.2 i6).2
  have i8 := (oneW_good s7 i7).2
  have i9 := (subW_good d s8.1 s8.2 i8).2
  have i10 := (edge1_good .add [] [s2.1, s3.1] s9.2 i9).2
  have hs11 : Sat s11.2 v := Sat.of_ext (zeroW_good s11.1 act s11.2 (subW_good s9.1 s10.1 s10.2 i10).2).1 hs
  have hs10 : Sat s10.2 v := Sat.of_ext (subW_good s9.1 s10.1 s10.2 i10).1 hs11
  have hs9 : Sat s9.2 v := Sat.of_ext (edge1_ext .add [] [s2.1, s3.1] s9.2) hs10
  have hs8 : Sat s8.2 v := Sat.of_ext (subW_good d s8.1 s8.2 i8).1 hs9
  have hs7 : Sat s7 v := Sat.of_ext (oneW_good s7 i7).1 hs8
  have hs6 : Sat s6.2 v := Sat.of_ext (zeroW_good s6.1 act s6.2 i6).1 hs7
  have hs5 : Sat s5.2 v := Sat.of_ext (subW_good x s5.1 s5.2 i5).1 hs6
  have hs4 : Sat s4.2 v := Sat.of_ext (edge1_ext .add [] [s4.1, s2.1] s4.2) hs5
  have hs3 : Sat s3.2 v := Sat.of_ext (edge1_ext .mul [] [s1.1, d] s3.2) hs4
  have hs2 : Sat s2.2 v := Sat.of_ext (allocRanged_good bd act s2.2 i2).1 hs3
  have hs1 : Sat s1.2 v := Sat.of_ext (allocRanged_good br act s1.2 i1).1 hs2
  have hq : (v s1.1).val < 2 ^ bq := allocRanged_sound bq act st hi v hs1 hon (by omega)
  have hr : (v s2.1).val < 2 ^ br := allocRanged_sound br act s1.2 i1 v hs2 hon hbr
  have hg : (v s3.1).val < 2 ^ bd := allocRanged_sound bd act s2.2 i2 v hs3 hon (by omega)
  have hz1 := zeroW_val s6.1 act s6.2 v hs7 hon
  have hz2 := zeroW_val s11.1 act s11.2 v hs hon
  have h6 := subW_val x s5.1 s5.2 v hs6
  have h5 : v s5.1 = Fp61.add (v s4.1) (v s2.1) := edgeOk_add _ _ _ v (hs5.1 _ (edge1_mem _ _ _ _))
  have h4 : v s4.1 = Fp61.mul (v s1.1) (v d) := edgeOk_mul _ _ _ v (hs4.1 _ (edge1_mem _ _ _ _))
  have h11 := subW_val s9.1 s10.1 s10.2 v hs11
  have h10 : v s10.1 = Fp61.add (v s2.1) (v s3.1) := edgeOk_add _ _ _ v (hs10.1 _ (edge1_mem _ _ _ _))
  have h9 := subW_val d s8.1 s8.2 v hs9
  have hone : v s8.1 = Fp61.one := oneW_val s7 i7 v hs8
  have hp59 := pow59
  have hqdl : (v s1.1).val * (v d).val < 2 ^ 59 := by
    have : (v s1.1).val * (v d).val < 2 ^ bq * 2 ^ bd := Nat.mul_lt_mul'' hq hd
    have h2 : 2 ^ bq * 2 ^ bd ≤ 2 ^ 59 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hqd
    omega
  have hr59 : 2 ^ br ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) hbr
  have hd59 : 2 ^ bd ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [eq_zero_iff_iv, h6, h5, iv_add, h4, iv_mul] at hz1
  rw [eq_zero_iff_iv, h11, h10, iv_add, h9, hone, iv_one] at hz2
  simp only [emod_l_add, emod_r_add, emod_l_mul, emod_r_mul, emod_l_sub, emod_r_sub] at hz1 hz2
  have hcast : (((v s1.1).val * (v d).val : Nat) : Int) = ((v s1.1).val : Int) * ((v d).val : Int) := by
    push_cast; rfl
  simp only [iv] at hz1 hz2
  have hxe : (v x).val = (v s1.1).val * (v d).val + (v s2.1).val := by omega
  have hdr : (v d).val = (v s2.1).val + (v s3.1).val + 1 := by omega
  have hu := (Nat.div_mod_unique (b := (v d).val) (a := (v x).val) (d := (v s1.1).val) (c := (v s2.1).val)
    (by omega)).mpr ⟨by rw [hxe, Nat.mul_comm]; omega, by omega⟩
  exact ⟨by omega, hu.1.symm, hu.2.symm⟩

/-! ## Bits and bitwise operations -/

/-- `Σ_{i<n} 2^i B i`, accumulated low to high as `Lower` does. -/
def bsum (B : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bsum B n + 2 ^ n * B n

theorem bsum_lt (B : Nat → Nat) : ∀ n, (∀ i < n, B i ≤ 1) → bsum B n < 2 ^ n
  | 0, _ => by simp [bsum]
  | n + 1, h => by
    have ih := bsum_lt B n (fun i hi => h i (by omega))
    have hb : 2 ^ n * B n ≤ 2 ^ n * 1 := Nat.mul_le_mul_left _ (h n (by omega))
    simp only [bsum, Nat.pow_succ]; omega

theorem testBit_bsum (B : Nat → Nat) : ∀ n, (∀ i < n, B i ≤ 1) → ∀ j,
    (bsum B n).testBit j = decide (j < n ∧ B j = 1)
  | 0, _, j => by simp [bsum, Nat.zero_testBit]
  | n + 1, h, j => by
    have ih := testBit_bsum B n (fun i hi => h i (by omega))
    have hlt := bsum_lt B n (fun i hi => h i (by omega))
    simp only [bsum]
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hj : j < n
    · rw [if_pos hj, ih j]
      exact decide_eq_decide.mpr ⟨fun h' => ⟨by omega, h'.2⟩, fun h' => ⟨hj, h'.2⟩⟩
    · rw [if_neg hj]
      have hb := h n (by omega)
      by_cases hjn : j = n
      · subst hjn
        simp only [Nat.sub_self, Nat.testBit_zero]
        exact decide_eq_decide.mpr ⟨fun h' => ⟨by omega, by omega⟩, fun h' => by omega⟩
      · have hlt2 : B n < 2 ^ (j - n) := by
          have : 2 ≤ 2 ^ (j - n) := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (j - n) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [Nat.testBit_lt_two_pow hlt2]
        exact (decide_eq_false (by omega)).symm

/-- A recomposition of `n` bits determines them: they are the binary digits of the value. -/
theorem bsum_bits (B : Nat → Nat) (n x : Nat) (h : ∀ i < n, B i ≤ 1) (hx : bsum B n = x) :
    ∀ i < n, B i = (x.testBit i).toNat := by
  intro i hi
  rw [← hx, testBit_bsum B n h i]
  have := h i hi
  by_cases h1 : B i = 1
  · simp [hi, h1]
  · simp [h1]; omega

/-- A bitwise operation recomposed from its bits. -/
theorem bsum_bitwise (f : Bool → Bool → Bool) (op : Nat → Nat → Nat) (x y n : Nat)
    (hop : ∀ i, (op x y).testBit i = f (x.testBit i) (y.testBit i))
    (hz : ∀ j, n ≤ j → f (x.testBit j) (y.testBit j) = false) :
    bsum (fun i => (f (x.testBit i) (y.testBit i)).toNat) n = op x y := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bsum _ n (fun i _ => Bool.toNat_le _) j, hop j]
  by_cases hj : j < n
  · cases f (x.testBit j) (y.testBit j) <;> simp [hj]
  · rw [hz j (by omega)]; simp [hj]

/-- The constant `konstW` recorded for a wire. -/
def constOf (st : LSt) (w : Nat) : Option Fp61 := (st.consts.find? (·.1 == w)).map (·.2)

theorem constOf_val (st : LSt) (hi : Inv st) (v : Assign) (hs : Sat st v) (w : Nat) (c : Fp61)
    (h : constOf st w = some c) : v w = c := by
  simp only [constOf, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have hw : p.1 = w := by simpa using List.find?_some hp
  have := edgeOk_const p.2 p.1 v (hs.1 _ (hi.2 p (List.mem_of_find?_eq_some hp)))
  rw [← hw]; exact this

/-- `n` boolean witnesses, bit `i` at index `i`. -/
def boolsW (act : Option Nat) : Nat → LSt → List Nat × LSt
  | 0, st => ([], st)
  | n + 1, st =>
    let s1 := boolsW act n st
    let s2 := boolW act s1.2
    (s1.1 ++ [s2.1], s2.2)

/-- `n` constant bits of `c`, bit `i` at index `i` (`Fp::new((c >> i) & 1)`). -/
def constBitsW (c : Nat) : Nat → LSt → List Nat × LSt
  | 0, st => ([], st)
  | n + 1, st =>
    let s1 := constBitsW c n st
    let s2 := konstW (Fp61.ofNat ((c >>> n) % 2)) s1.2
    (s1.1 ++ [s2.1], s2.2)

/-- The recomposition `acc + Σ 2^i b_i` from index `i` on (`Lower::bits_of`). -/
def recompGo : Nat → Nat → List Nat → LSt → Nat × LSt
  | _, acc, [], st => (acc, st)
  | i, acc, b :: bs, st =>
    let s1 := scaleW (Fp61.ofNat (2 ^ i)) b st
    let s2 := addW acc s1.1 s1.2
    recompGo (i + 1) s2.1 bs s2.2

/-- `Lower::bits_of` on a wire of static width `w`: the wire itself at `w = 1`, constant wires for
a constant, else `w` boolean witnesses whose recomposition is checked against `x`. -/
def bitsW (x w : Nat) (act : Option Nat) (st : LSt) : List Nat × LSt :=
  if w = 1 then ([x], st)
  else match constOf st x with
    | some c => constBitsW c.val w st
    | none =>
      if w = 0 then ([], st)
      else
        match boolsW act w st with
        | ([], s1) => ([], s1)
        | (b0 :: bs, s1) =>
          let s2 := recompGo 1 b0 bs s1
          let s3 := subW x s2.1 s2.2
          (b0 :: bs, zeroW s3.1 act s3.2)

theorem boolsW_good (act : Option Nat) : ∀ n, Good (boolsW act n)
  | 0 => fun st hi => ⟨Ext.refl st, hi⟩
  | n + 1 => fun st hi => by
    obtain ⟨e1, i1⟩ := boolsW_good act n st hi
    obtain ⟨e2, i2⟩ := boolW_good act _ i1
    exact ⟨e1.trans e2, i2⟩

theorem boolsW_length (act : Option Nat) : ∀ n st, (boolsW act n st).1.length = n
  | 0, _ => rfl
  | n + 1, st => by simp [boolsW, boolsW_length act n st]

theorem boolsW_sound (act : Option Nat) (v : Assign) (hon : On v act) : ∀ n st, Inv st →
    Sat (boolsW act n st).2 v → ∀ b ∈ (boolsW act n st).1, (v b).val ≤ 1
  | 0, _, _, _ => by simp [boolsW]
  | n + 1, st, hi, hs => by
    have i1 := (boolsW_good act n st hi).2
    have hs1 := Sat.of_ext (boolW_good act _ i1).1 hs
    intro b hb
    simp only [boolsW, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact boolsW_sound act v hon n st hi hs1 b hb
    · rcases boolW_sound act _ i1 v hs hon with h | h <;> simp only [iv] at h <;> omega

theorem constBitsW_good (c : Nat) : ∀ n, Good (constBitsW c n)
  | 0 => fun st hi => ⟨Ext.refl st, hi⟩
  | n + 1 => fun st hi => by
    obtain ⟨e1, i1⟩ := constBitsW_good c n st hi
    obtain ⟨e2, i2⟩ := konstW_good _ _ i1
    exact ⟨e1.trans e2, i2⟩

theorem constBitsW_length (c : Nat) : ∀ n st, (constBitsW c n st).1.length = n
  | 0, _ => rfl
  | n + 1, st => by simp [constBitsW, constBitsW_length c n st]

theorem constBitsW_sound (c : Nat) (v : Assign) : ∀ n st, Inv st → Sat (constBitsW c n st).2 v →
    ∀ i (h : i < n), (v ((constBitsW c n st).1[i]'(by rw [constBitsW_length]; exact h))).val =
      (c.testBit i).toNat
  | 0, _, _, _, i, h => absurd h (Nat.not_lt_zero _)
  | n + 1, st, hi, hs, i, h => by
    have i1 := (constBitsW_good c n st hi).2
    have hs1 := Sat.of_ext (konstW_good _ _ i1).1 hs
    simp only [constBitsW]
    by_cases hin : i < n
    · rw [List.getElem_append_left (by rw [constBitsW_length]; exact hin)]
      exact constBitsW_sound c v n st hi hs1 i hin
    · have hi' : i = n := by omega
      subst hi'
      rw [List.getElem_append_right (by rw [constBitsW_length]; omega)]
      simp only [constBitsW_length, Nat.sub_self, List.getElem_singleton]
      rw [konstW_val _ _ v hs]
      simp only [Fp61.ofNat, p61_lit, Nat.testBit, Nat.one_and_eq_mod_two]
      have : (c >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [Nat.mod_eq_of_lt (by omega)]
      rcases Nat.mod_two_eq_zero_or_one (c >>> i) with h0 | h0 <;> simp [h0]

theorem recompGo_good : ∀ (i acc : Nat) (bs : List Nat), Good (recompGo i acc bs)
  | _, _, [] => fun st hi => ⟨Ext.refl st, hi⟩
  | i, acc, b :: bs => fun st hi => by
    obtain ⟨e1, i1⟩ := edge1_good (.scale (Fp61.ofNat (2 ^ i))) [] [b] st hi
    obtain ⟨e2, i2⟩ := edge1_good .add [] [acc, (scaleW (Fp61.ofNat (2 ^ i)) b st).1] _ i1
    obtain ⟨e3, i3⟩ := recompGo_good (i + 1) _ bs _ i2
    exact ⟨e1.trans (e2.trans e3), i3⟩

theorem pow_lt_p61 (i : Nat) (h : i ≤ 60) : 2 ^ i < p61 := by
  have : 2 ^ i ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) h
  rw [p61_lit]; have : (2 : Nat) ^ 60 = 1152921504606846976 := by decide
  omega

/-- One step `acc + 2^i b` with `acc < 2^i`, `b ≤ 1`, `i < 60`: no reduction mod `p`. -/
theorem addScaled_val (acc b o1 o2 i : Nat) (c : Fp61) (v : Assign) (hc : c = Fp61.ofNat (2 ^ i))
    (h1 : v o1 = Fp61.mul c (v b)) (h2 : v o2 = Fp61.add (v acc) (v o1))
    (hacc : (v acc).val < 2 ^ i) (hb : (v b).val ≤ 1) (hi : i < 60) :
    (v o2).val = (v acc).val + 2 ^ i * (v b).val := by
  have hp := pow_lt_p61 i (by omega)
  have hp1 := pow_lt_p61 (i + 1) (by omega)
  rw [Nat.pow_succ] at hp1
  have hcv : c.val = 2 ^ i := by rw [hc]; simp only [Fp61.ofNat]; exact Nat.mod_eq_of_lt hp
  have hm : 2 ^ i * (v b).val ≤ 2 ^ i * 1 := Nat.mul_le_mul_left _ hb
  have h1v : (v o1).val = 2 ^ i * (v b).val := by
    rw [h1, Fp61.mul_val, hcv]; exact Nat.mod_eq_of_lt (by omega)
  rw [h2, Fp61.add_val, h1v]; exact Nat.mod_eq_of_lt (by omega)

theorem recompGo_ext : ∀ (i acc : Nat) (bs : List Nat) (st : LSt), Ext st (recompGo i acc bs st).2
  | _, _, [], st => Ext.refl st
  | i, acc, b :: bs, st => by
    simp only [recompGo]
    exact (edge1_ext _ _ _ st).trans ((edge1_ext _ _ _ _).trans (recompGo_ext _ _ bs _))

theorem recompGo_sound (v : Assign) (B : Nat → Nat) :
    ∀ (bs : List Nat) (i acc : Nat) (st : LSt), Sat (recompGo i acc bs st).2 v →
      (v acc).val = bsum B i → (∀ k (h : k < bs.length), (v bs[k]).val = B (i + k)) →
      (∀ j < i + bs.length, B j ≤ 1) → i + bs.length ≤ 60 →
      (v (recompGo i acc bs st).1).val = bsum B (i + bs.length)
  | [], i, acc, st, _, ha, _, _, _ => by simpa [recompGo] using ha
  | b :: bs, i, acc, st, hs, ha, hb, hB, hl => by
    simp only [recompGo] at hs ⊢
    let s1 := scaleW (Fp61.ofNat (2 ^ i)) b st
    let s2 := addW acc s1.1 s1.2
    have hs2 : Sat s2.2 v := Sat.of_ext (recompGo_ext (i + 1) s2.1 bs s2.2) hs
    have hs1 : Sat s1.2 v := Sat.of_ext (edge1_ext _ _ _ _) hs2
    have h1 : v s1.1 = Fp61.mul (Fp61.ofNat (2 ^ i)) (v b) := edgeOk_scale _ _ _ v (hs1.1 _ (edge1_mem _ _ _ _))
    have h2 : v s2.1 = Fp61.add (v acc) (v s1.1) := edgeOk_add _ _ _ v (hs2.1 _ (edge1_mem _ _ _ _))
    have hb0 : (v b).val = B i := hb 0 (by simp)
    have hlt : (v acc).val < 2 ^ i := by
      rw [ha]; exact bsum_lt B i (fun j hj => hB j (by simp; omega))
    have hv : (v s2.1).val = bsum B (i + 1) := by
      rw [addScaled_val acc b s1.1 s2.1 i _ v rfl h1 h2 hlt (by rw [hb0]; exact hB i (by simp)) (by simp at hl; omega),
        ha, hb0]; rfl
    have := recompGo_sound v B bs (i + 1) s2.1 s2.2 hs hv
      (fun k hk => by
        have := hb (k + 1) (by simp; omega); simp only [List.getElem_cons_succ] at this
        rw [this]; congr 1; omega)
      (fun j hj => hB j (by simp; omega)) (by simp at hl; omega)
    rw [this]; congr 1; simp; omega

theorem bitsW_good (x w : Nat) (act : Option Nat) : Good (bitsW x w act) := by
  intro st hi
  obtain ⟨e1, i1⟩ := boolsW_good act w st hi
  unfold bitsW
  split
  · exact ⟨Ext.refl st, hi⟩
  · split
    · exact constBitsW_good _ w st hi
    · split
      · exact ⟨Ext.refl st, hi⟩
      · split
        · rename_i h; rw [h] at e1 i1; exact ⟨e1, i1⟩
        · rename_i b0 bs s1 h
          rw [h] at e1 i1
          obtain ⟨e2, i2⟩ := recompGo_good 1 b0 bs _ i1
          obtain ⟨e3, i3⟩ := subW_good x _ _ i2
          obtain ⟨e4, i4⟩ := zeroW_good _ act _ i3
          exact ⟨e1.trans (e2.trans (e3.trans e4)), i4⟩

theorem bitsW_length (x w : Nat) (act : Option Nat) (st : LSt) : (bitsW x w act st).1.length = w := by
  have hl := boolsW_length act w st
  unfold bitsW
  split
  · simp_all
  · split
    · exact constBitsW_length _ w st
    · split
      · simp_all
      · split
        · rename_i h; rw [h] at hl; simp at hl; omega
        · rename_i h; rw [h] at hl; exact hl

/-- **Bits.** On `x < 2^w` (`w ≤ 59`), bit `i` of `bitsW x w` is bit `i` of `x`. -/
theorem bitsW_sound (x w : Nat) (act : Option Nat) (st : LSt) (hi : Inv st) (v : Assign)
    (hs : Sat (bitsW x w act st).2 v) (hon : On v act) (hw : w ≤ 59) (hx : (v x).val < 2 ^ w) :
    ∀ i < w, (v ((bitsW x w act st).1.getD i 0)).val = ((v x).val.testBit i).toNat := by
  intro i hiw
  have hlen := bitsW_length x w act st
  have hl := boolsW_length act w st
  have hbool := boolsW_sound act v hon w st hi
  have i1 := (boolsW_good act w st hi).2
  by_cases h1 : w = 1
  · subst h1
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [bitsW, ↓reduceIte, List.getD_cons_zero, Nat.testBit_zero]
    rcases Nat.lt_or_ge (v x).val 1 with h | h
    · have : (v x).val = 0 := by omega
      simp [this]
    · have : (v x).val = 1 := by simp at hx; omega
      simp [this]
  cases hc : constOf st x with
  | some c =>
    simp only [bitsW, if_neg h1, hc] at hs hlen ⊢
    rw [getD_of_lt _ _ (by omega)]
    have hsx : Sat st v := Sat.of_ext (constBitsW_good _ w st hi).1 hs
    rw [constOf_val st hi v hsx x c hc]
    exact constBitsW_sound c.val v w st hi hs i hiw
  | none =>
    have h0 : ¬ w = 0 := by omega
    rcases hbs : boolsW act w st with ⟨bl, s1⟩
    rw [hbs] at hl hbool i1
    cases bl with
    | nil => simp at hl; omega
    | cons b0 bs =>
      simp only [bitsW, if_neg h1, hc, if_neg h0, hbs] at hs hlen ⊢
      simp only at hbool i1 hl
      rw [getD_of_lt _ _ (by simp at hl ⊢; omega)]
      let s2 := recompGo 1 b0 bs s1
      let s3 := subW x s2.1 s2.2
      have i2 := (recompGo_good 1 b0 bs _ i1).2
      have hs3 : Sat s3.2 v := Sat.of_ext (zeroW_good s3.1 act s3.2 (subW_good x _ _ i2).2).1 hs
      have hs2 : Sat s2.2 v := Sat.of_ext (subW_good x _ _ i2).1 hs3
      have hs1 : Sat s1 v := Sat.of_ext (recompGo_ext 1 b0 bs _) hs2
      have hb := hbool hs1
      let B : Nat → Nat := fun j => (v ((b0 :: bs).getD j 0)).val
      have hB : ∀ j < w, B j ≤ 1 := fun j hj => by
        simp only [B]; rw [getD_of_lt _ _ (by omega)]; exact hb _ (List.getElem_mem _)
      have hrec := recompGo_sound v B bs 1 b0 _ hs2
        (by simp [B, bsum])
        (fun k hk => by
          simp only [B]; rw [getD_of_lt _ _ (by simp; omega)]; simp only [Nat.add_comm 1 k, List.getElem_cons_succ])
        (fun j hj => hB j (by simp at hl; omega)) (by simp at hl; omega)
      have hz := zeroW_val s3.1 act s3.2 v hs hon
      have hd := subW_val x s2.1 s2.2 v hs3
      rw [eq_zero_iff_iv] at hz; rw [hz] at hd
      have := iv_lt (v x); have := iv_lt (v s2.1); have := iv_nonneg (v x); have := iv_nonneg (v s2.1)
      have heq : (v x).val = (v s2.1).val := by simp only [iv] at *; omega
      have hlw : 1 + bs.length = w := by simp at hl; omega
      rw [hlw] at hrec
      have := bsum_bits B w (v x).val hB (by rw [heq]; exact hrec.symm) i hiw
      simp only [B] at this
      rw [getD_of_lt _ _ (by simp at hl; omega)] at this
      exact this

/-- The bitwise word operations. -/
inductive BitOp where
  | and
  | or
  | xor
  deriving DecidableEq, Repr

/-- The operation on one bit. -/
def BitOp.f : BitOp → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b
  | .xor, a, b => Bool.xor a b

/-- The operation on words. -/
def BitOp.nat : BitOp → Nat → Nat → Nat
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

/-- The static width of the result (`Lower::word_op`). -/
def BitOp.width : BitOp → Nat → Nat → Nat
  | .and, a, b => min a b
  | _, a, b => max a b

theorem BitOp.testBit_nat (op : BitOp) (x y i : Nat) :
    (op.nat x y).testBit i = op.f (x.testBit i) (y.testBit i) := by
  cases op <;> simp [BitOp.nat, BitOp.f]

/-- One result bit from bits `a`, `c`: `a c`, `a + c - a c`, `a + c - 2 a c`. -/
def bitOpW : BitOp → Nat → Nat → LSt → Nat × LSt
  | .and, a, c, st => mulW a c st
  | .or, a, c, st =>
    let s1 := mulW a c st
    let s2 := addW a c s1.2
    subW s2.1 s1.1 s2.2
  | .xor, a, c, st =>
    let s1 := mulW a c st
    let s2 := addW a c s1.2
    let s3 := scaleW (Fp61.ofNat 2) s1.1 s2.2
    subW s2.1 s3.1 s3.2

/-- The place value of result bit `i`: the bit at `i = 0`, `2^i bit` after. -/
def bitTermW (i b : Nat) (st : LSt) : Nat × LSt :=
  if i = 0 then (b, st) else scaleW (Fp61.ofNat (2 ^ i)) b st

def bitwiseGo (op : BitOp) (xb yb : List Nat) (zero : Nat) : Nat → Nat → Option Nat → LSt → Option Nat × LSt
  | _, 0, acc, st => (acc, st)
  | i, n + 1, acc, st =>
    let s1 := bitOpW op (xb.getD i zero) (yb.getD i zero) st
    let s2 := bitTermW i s1.1 s1.2
    let s3 := accW acc s2.1 s2.2
    bitwiseGo op xb yb zero (i + 1) n (some s3.1) s3.2

/-- `Lower::word_op` on `And`/`Or`/`Xor` (after the mask shortcut, which is the caller's): both
operands to bits, a shared constant `0` for missing bits, then the recombined result. -/
def bitwiseW (op : BitOp) (x bx y by_ : Nat) (act : Option Nat) (st : LSt) : Nat × LSt :=
  let s1 := bitsW x bx act st
  let s2 := bitsW y by_ act s1.2
  let s3 := konstW Fp61.zero s2.2
  let n := max s1.1.length s2.1.length
  let r := bitwiseGo op s1.1 s2.1 s3.1 0 (min n (max (op.width bx by_) 1)) none s3.2
  (r.1.getD s3.1, r.2)

theorem subW_ext (a b : Nat) (st : LSt) : Ext st (subW a b st).2 :=
  (edge1_ext _ _ _ st).trans (edge1_ext _ _ _ _)

theorem subW_eq (a b : Nat) (st : LSt) (v : Assign) (hs : Sat (subW a b st).2 v) :
    v (subW a b st).1 = Fp61.add (v a) (Fp61.mul (Fp61.neg Fp61.one) (v b)) := by
  let s1 := scaleW (Fp61.neg Fp61.one) b st
  have hs1 : Sat s1.2 v := Sat.of_ext (edge1_ext _ _ _ s1.2) hs
  have h1 : v s1.1 = Fp61.mul (Fp61.neg Fp61.one) (v b) := edgeOk_scale _ _ _ v (hs1.1 _ (edge1_mem _ _ _ st))
  have h2 : v (subW a b st).1 = Fp61.add (v a) (v s1.1) := edgeOk_add _ _ _ v (hs.1 _ (edge1_mem _ _ _ s1.2))
  rw [h2, h1]

theorem bitOpW_good (op : BitOp) (a c : Nat) : Good (bitOpW op a c) := by
  intro st hi
  cases op with
  | and => exact edge1_good _ _ _ st hi
  | or =>
    obtain ⟨e1, i1⟩ := edge1_good .mul [] [a, c] st hi
    obtain ⟨e2, i2⟩ := edge1_good .add [] [a, c] _ i1
    obtain ⟨e3, i3⟩ := subW_good _ _ _ i2
    exact ⟨e1.trans (e2.trans e3), i3⟩
  | xor =>
    obtain ⟨e1, i1⟩ := edge1_good .mul [] [a, c] st hi
    obtain ⟨e2, i2⟩ := edge1_good .add [] [a, c] _ i1
    obtain ⟨e3, i3⟩ := edge1_good _ _ _ _ i2
    obtain ⟨e4, i4⟩ := subW_good _ _ _ i3
    exact ⟨e1.trans (e2.trans (e3.trans e4)), i4⟩

theorem fp_of_bit (a : Fp61) (p : Bool) (h : a.val = p.toNat) : a = Fp61.ofNat p.toNat :=
  Fp61.ext (by rw [h]; cases p <;> rfl)

theorem bitOpW_val (op : BitOp) (a c : Nat) (st : LSt) (v : Assign) (p q : Bool)
    (ha : (v a).val = p.toNat) (hc : (v c).val = q.toNat) (hs : Sat (bitOpW op a c st).2 v) :
    (v (bitOpW op a c st).1).val = (op.f p q).toNat := by
  have ha' := fp_of_bit _ _ ha
  have hc' := fp_of_bit _ _ hc
  cases op with
  | and =>
    simp only [bitOpW, mulW] at hs ⊢
    rw [edgeOk_mul _ _ _ v (hs.1 _ (edge1_mem _ _ _ _)), ha', hc']
    cases p <;> cases q <;> rfl
  | or =>
    simp only [bitOpW, mulW, addW] at hs ⊢
    have hs2 := Sat.of_ext (subW_ext _ _ _) hs
    have hs1 := Sat.of_ext (edge1_ext _ _ _ _) hs2
    rw [subW_eq _ _ _ v hs, edgeOk_add _ _ _ v (hs2.1 _ (edge1_mem _ _ _ _)),
      edgeOk_mul _ _ _ v (hs1.1 _ (edge1_mem _ _ _ _)), ha', hc']
    cases p <;> cases q <;> rfl
  | xor =>
    simp only [bitOpW, mulW, addW, scaleW] at hs ⊢
    have hs3 := Sat.of_ext (subW_ext _ _ _) hs
    have hs2 := Sat.of_ext (edge1_ext _ _ _ _) hs3
    have hs1 := Sat.of_ext (edge1_ext _ _ _ _) hs2
    rw [subW_eq _ _ _ v hs, edgeOk_add _ _ _ v (hs2.1 _ (edge1_mem _ _ _ _)),
      edgeOk_scale _ _ _ v (hs3.1 _ (edge1_mem _ _ _ _)), edgeOk_mul _ _ _ v (hs1.1 _ (edge1_mem _ _ _ _)), ha', hc']
    cases p <;> cases q <;> rfl

theorem bitOpW_ext (op : BitOp) (a c : Nat) (st : LSt) : Ext st (bitOpW op a c st).2 := by
  cases op with
  | and => exact edge1_ext _ _ _ st
  | or => exact (edge1_ext _ _ _ st).trans ((edge1_ext _ _ _ _).trans (subW_ext _ _ _))
  | xor => exact (edge1_ext _ _ _ st).trans ((edge1_ext _ _ _ _).trans ((edge1_ext _ _ _ _).trans (subW_ext _ _ _)))

theorem bitTermW_ext (i b : Nat) (st : LSt) : Ext st (bitTermW i b st).2 := by
  unfold bitTermW; split
  · exact Ext.refl st
  · exact edge1_ext _ _ _ st

theorem accW_ext (acc : Option Nat) (t : Nat) (st : LSt) : Ext st (accW acc t st).2 := by
  cases acc with
  | none => exact Ext.refl st
  | some a => exact edge1_ext _ _ _ st

theorem bitwiseGo_ext (op : BitOp) (xb yb : List Nat) (zero : Nat) :
    ∀ (i n : Nat) (acc : Option Nat) (st : LSt), Ext st (bitwiseGo op xb yb zero i n acc st).2
  | _, 0, _, st => Ext.refl st
  | i, n + 1, acc, st => by
    simp only [bitwiseGo]
    exact (bitOpW_ext _ _ _ st).trans ((bitTermW_ext _ _ _).trans ((accW_ext _ _ _).trans
      (bitwiseGo_ext op xb yb zero _ n _ _)))

theorem bitwiseGo_good (op : BitOp) (xb yb : List Nat) (zero : Nat) :
    ∀ (i n : Nat) (acc : Option Nat), Good (bitwiseGo op xb yb zero i n acc)
  | _, 0, _ => fun st hi => ⟨Ext.refl st, hi⟩
  | i, n + 1, acc => fun st hi => by
    refine ⟨bitwiseGo_ext op xb yb zero i (n + 1) acc st, ?_⟩
    simp only [bitwiseGo]
    let s1 := bitOpW op (xb.getD i zero) (yb.getD i zero) st
    let s2 := bitTermW i s1.1 s1.2
    obtain ⟨_, i1⟩ := bitOpW_good op (xb.getD i zero) (yb.getD i zero) st hi
    have i2 : Inv s2.2 := by
      simp only [s2]; unfold bitTermW; split
      · exact i1
      · exact (edge1_good _ _ _ _ i1).2
    have i3 : Inv (accW acc s2.1 s2.2).2 := by
      cases acc with
      | none => exact i2
      | some a => exact (edge1_good _ _ _ _ i2).2
    exact (bitwiseGo_good op xb yb zero _ n _ _ i3).2

/-- The running sum of the result bits computed so far. -/
def AccB (v : Assign) (F : Nat → Nat) (i : Nat) : Option Nat → Prop
  | none => i = 0
  | some a => 0 < i ∧ (v a).val = bsum F i

theorem bitwiseGo_sound (op : BitOp) (xb yb : List Nat) (zero : Nat) (v : Assign) (x y : Nat)
    (hxb : ∀ j, (v (xb.getD j zero)).val = (x.testBit j).toNat)
    (hyb : ∀ j, (v (yb.getD j zero)).val = (y.testBit j).toNat) :
    ∀ (n i : Nat) (acc : Option Nat) (st : LSt), Sat (bitwiseGo op xb yb zero i n acc st).2 v →
      AccB v (fun j => (op.f (x.testBit j) (y.testBit j)).toNat) i acc → i + n ≤ 59 →
      AccB v (fun j => (op.f (x.testBit j) (y.testBit j)).toNat) (i + n) (bitwiseGo op xb yb zero i n acc st).1
  | 0, i, acc, st, _, ha, _ => by simpa [bitwiseGo] using ha
  | n + 1, i, acc, st, hs, ha, hl => by
    simp only [bitwiseGo] at hs ⊢
    let F : Nat → Nat := fun j => (op.f (x.testBit j) (y.testBit j)).toNat
    let s1 := bitOpW op (xb.getD i zero) (yb.getD i zero) st
    let s2 := bitTermW i s1.1 s1.2
    let s3 := accW acc s2.1 s2.2
    have hs3 : Sat s3.2 v := Sat.of_ext (bitwiseGo_ext op xb yb zero _ n _ _) hs
    have hs2 : Sat s2.2 v := Sat.of_ext (accW_ext _ _ _) hs3
    have hs1 : Sat s1.2 v := Sat.of_ext (bitTermW_ext _ _ _) hs2
    have hF : ∀ j, F j ≤ 1 := fun j => Bool.toNat_le _
    have hbit : (v s1.1).val = F i := bitOpW_val op _ _ st v _ _ (hxb i) (hyb i) hs1
    have hnext : AccB v F (i + 1) (some s3.1) := by
      refine ⟨by omega, ?_⟩
      cases acc with
      | none =>
        simp only [AccB] at ha; subst ha
        simp only [s3, s2, accW, bitTermW, ↓reduceIte]
        rw [hbit]; simp [bsum]
      | some a =>
        obtain ⟨hpos, hav⟩ := ha
        have hne : i ≠ 0 := by omega
        simp only [s3, accW] at hs3 ⊢
        simp only [s2, bitTermW, if_neg hne] at hs3 hs2 ⊢
        simp only [addW, scaleW] at hs3 hs2 ⊢
        have h1 := edgeOk_scale _ _ _ v (hs2.1 _ (edge1_mem _ _ _ _))
        have h2 := edgeOk_add _ _ _ v (hs3.1 _ (edge1_mem _ _ _ _))
        have hlt : (v a).val < 2 ^ i := by rw [hav]; exact bsum_lt F i (fun j _ => hF j)
        rw [addScaled_val a s1.1 _ _ i _ v rfl h1 h2 hlt (by rw [hbit]; exact hF i) (by omega), hav, hbit]
        rfl
    have := bitwiseGo_sound op xb yb zero v x y hxb hyb n (i + 1) (some s3.1) s3.2 hs hnext (by omega)
    rw [show i + (n + 1) = i + 1 + n by omega]; exact this

theorem bitwiseW_good (op : BitOp) (x bx y by_ : Nat) (act : Option Nat) : Good (bitwiseW op x bx y by_ act) := by
  intro st hi
  obtain ⟨e1, i1⟩ := bitsW_good x bx act st hi
  obtain ⟨e2, i2⟩ := bitsW_good y by_ act _ i1
  obtain ⟨e3, i3⟩ := konstW_good Fp61.zero _ i2
  obtain ⟨e4, i4⟩ := bitwiseGo_good op _ _ _ 0 _ none _ i3
  exact ⟨e1.trans (e2.trans (e3.trans e4)), i4⟩

/-- Bit `j` of a wire's bit list, or the shared zero past its width. -/
theorem bits_getD (x w zero : Nat) (act : Option Nat) (st : LSt) (hi : Inv st) (v : Assign)
    (hs : Sat (bitsW x w act st).2 v) (hon : On v act) (hw : w ≤ 59) (hx : (v x).val < 2 ^ w)
    (hz : (v zero).val = 0) (j : Nat) :
    (v ((bitsW x w act st).1.getD j zero)).val = ((v x).val.testBit j).toNat := by
  by_cases hj : j < w
  · have := bitsW_sound x w act st hi v hs hon hw hx j hj
    rw [getD_of_lt _ _ (by rw [bitsW_length]; exact hj)] at this ⊢
    exact this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [bitsW_length]; omega)]
    simp only [Option.getD_none, hz]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

/-- **Bitwise.** On `x < 2^bx`, `y < 2^by` (both `≤ 59`), `bitwiseW op` is `op` on the values, and
it is `< 2^(op.width bx by)`. -/
theorem bitwiseW_sound (op : BitOp) (x bx y by_ : Nat) (act : Option Nat) (st : LSt) (hi : Inv st)
    (v : Assign) (hs : Sat (bitwiseW op x bx y by_ act st).2 v) (hon : On v act) (hbx : bx ≤ 59)
    (hby : by_ ≤ 59) (hx : (v x).val < 2 ^ bx) (hy : (v y).val < 2 ^ by_) :
    (v (bitwiseW op x bx y by_ act st).1).val = op.nat (v x).val (v y).val ∧
    (v (bitwiseW op x bx y by_ act st).1).val < 2 ^ (op.width bx by_) := by
  let s1 := bitsW x bx act st
  let s2 := bitsW y by_ act s1.2
  let s3 := konstW Fp61.zero s2.2
  have i1 := (bitsW_good x bx act st hi).2
  have i2 := (bitsW_good y by_ act _ i1).2
  have hl1 := bitsW_length x bx act st
  have hl2 := bitsW_length y by_ act s1.2
  let L := min (max s1.1.length s2.1.length) (max (op.width bx by_) 1)
  have hs3 : Sat s3.2 v := Sat.of_ext (bitwiseGo_ext op _ _ _ 0 L none _) hs
  have hs2 : Sat s2.2 v := Sat.of_ext (edge1_ext _ _ _ _) hs3
  have hs1 : Sat s1.2 v := Sat.of_ext (bitsW_good y by_ act _ i1).1 hs2
  have hz : (v s3.1).val = 0 := by rw [konstW_val _ _ v hs3]; rfl
  have hxb := bits_getD x bx s3.1 act st hi v hs1 hon hbx hx hz
  have hyb := bits_getD y by_ s3.1 act s1.2 i1 v hs2 hon hby hy hz
  have hL : L ≤ 59 := by simp only [L, s1, s2, hl1, hl2]; cases op <;> simp [BitOp.width] <;> omega
  have hacc := bitwiseGo_sound op s1.1 s2.1 s3.1 v (v x).val (v y).val hxb hyb L 0 none s3.2 hs rfl (by omega)
  simp only [Nat.zero_add] at hacc
  have hbx' : ∀ j, bx ≤ j → (v x).val.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj))
  have hby' : ∀ j, by_ ≤ j → (v y).val.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hj))
  have hzero : ∀ j, L ≤ j → op.f ((v x).val.testBit j) ((v y).val.testBit j) = false := by
    intro j hj
    simp only [L, s1, s2, hl1, hl2] at hj
    cases op with
    | and =>
      simp only [BitOp.width] at hj; simp only [BitOp.f]
      rcases Nat.le_total bx by_ with h | h
      · rw [hbx' j (by omega)]; rfl
      · rw [hby' j (by omega)]; simp
    | or => simp only [BitOp.width] at hj; simp only [BitOp.f]; rw [hbx' j (by omega), hby' j (by omega)]; rfl
    | xor => simp only [BitOp.width] at hj; simp only [BitOp.f]; rw [hbx' j (by omega), hby' j (by omega)]; rfl
  have hsum := bsum_bitwise op.f op.nat (v x).val (v y).val L (op.testBit_nat _ _) hzero
  have hval : (v (bitwiseW op x bx y by_ act st).1).val = op.nat (v x).val (v y).val := by
    show (v ((bitwiseGo op s1.1 s2.1 s3.1 0 L none s3.2).1.getD s3.1)).val = _
    rw [← hsum]
    cases h : (bitwiseGo op s1.1 s2.1 s3.1 0 L none s3.2).1 with
    | none => rw [h] at hacc; simp only [AccB] at hacc; rw [hacc]; simpa [bsum] using hz
    | some a => rw [h] at hacc; exact hacc.2
  refine ⟨hval, ?_⟩
  rw [hval]
  cases op with
  | and =>
    simp only [BitOp.nat, BitOp.width]
    rcases Nat.le_total bx by_ with h | h
    · rw [Nat.min_eq_left h]; rw [Nat.and_comm]; exact Nat.and_lt_two_pow _ hx
    · rw [Nat.min_eq_right h]; exact Nat.and_lt_two_pow _ hy
  | or =>
    simp only [BitOp.nat, BitOp.width]
    exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
  | xor =>
    simp only [BitOp.nat, BitOp.width]
    exact Nat.xor_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))

/-! ## Falsifiers

Each falsifier runs a gadget from a concrete state, fills the wires by evaluating its edges from a
chosen witness (`fill`), and checks satisfaction with `satB` (`satB_iff`: it decides `Sat`). A
forged witness that a weakened gadget accepts, breaking the gadget's fact, is rejected by the
real one; the honest witness is accepted. -/

def satB (st : LSt) (v : Assign) : Bool :=
  st.edges.all (fun e => edgeOk e v) && st.zeros.all (fun z => decide (v z = Fp61.zero))

theorem satB_iff (st : LSt) (v : Assign) : satB st v = true ↔ Sat st v := by
  simp [satB, Sat, List.all_eq_true]

/-- The value an edge writes on its one target. -/
def edgeVal (e : Edge) (v : Assign) : Fp61 :=
  match e.op.lookupLen? with
  | some _ => e.pl.getD (v (e.srcs.getD 0 0)).val Fp61.zero
  | none => portVal (e.op.terms e.pl) (e.srcs.map v) 0

/-- Evaluate one-target edges in order on top of `v`. -/
def evalEdges : List Edge → Assign → Assign
  | [], v => v
  | e :: es, v => evalEdges es (fun w => if w = e.tgts.getD 0 0 then edgeVal e v else v w)

/-- The assignment of a state's wires from the values `base` of its inputs and witnesses. -/
def fill (st : LSt) (base : Assign) : Assign := evalEdges st.edges.reverse base

def emptySt (n : Nat) : LSt := ⟨n, [], [], [], [], none, [], []⟩

/-- Values from a list, `0` elsewhere. -/
def vals (xs : List (Nat × Nat)) : Assign := fun w =>
  match xs.find? (·.1 == w) with
  | some p => Fp61.ofNat p.2
  | none => Fp61.zero

/-- Without the top-limb check, one limb read through the table is all a 4-bit range check
would be: the limb `16` passes it. -/
def rangeWeak (st : LSt) : Nat × LSt := lookupW st

-- `allocRanged 4`: wire 0 the limb index, 1 the limb, 2 the shifted index, 3 the shifted limb.
theorem falsifier_range_top_limb :
    satB (allocRanged 4 none (emptySt 0)).2 (fill (allocRanged 4 none (emptySt 0)).2 (vals [(0, 15), (2, 255)])) = true ∧
    satB (rangeWeak (emptySt 0)).2 (fill (rangeWeak (emptySt 0)).2 (vals [(0, 16)])) = true ∧
    (fill (rangeWeak (emptySt 0)).2 (vals [(0, 16)]) (rangeWeak (emptySt 0)).1).val = 16 ∧
    satB (allocRanged 4 none (emptySt 0)).2 (fill (allocRanged 4 none (emptySt 0)).2 (vals [(0, 16), (2, 255)])) = false ∧
    satB (allocRanged 4 none (emptySt 0)).2 (fill (allocRanged 4 none (emptySt 0)).2 (vals [(0, 16), (2, 256)])) = false := by
  decide +kernel

/-- `ltuW` with a plain witness for `c` (no booleanity check). -/
def ltuWeak (x y w : Nat) (act : Option Nat) (st : LSt) : Nat × LSt :=
  let s1 := witW .field st
  let s2 := allocRanged w act s1.2
  let s3 := subW x y s2.2
  let s4 := subW s3.1 s2.1 s3.2
  let s5 := scaleW (Fp61.ofNat 2) y s4.2
  let s6 := scaleW (Fp61.ofNat 2) x s5.2
  let s7 := oneW s6.2
  let s8 := subW s5.1 s6.1 s7.2
  let s9 := subW s8.1 s7.1 s8.2
  let s10 := mulW s1.1 s9.1 s9.2
  let s11 := addW s4.1 s10.1 s10.2
  (s1.1, zeroW s11.1 act s11.2)

-- Inputs: wire 0 is `x = 0`, wire 1 is `y = 1`. The witnesses of `ltuW 0 1 1` are wires 2 (`c`),
-- 7 (the gap's limb index) and 9 (its shifted index, `limb + 254`); of `ltuWeak`, 2, 3 and 5.
-- The forgery `c = 2`, gap `1` solves `(x - y - d) + c (2 y - 2 x - 1) = 0` (`-2 + 2 = 0`).
theorem falsifier_ltu_boolean :
    satB (ltuW 0 1 1 none (emptySt 2)).2 (fill (ltuW 0 1 1 none (emptySt 2)).2 (vals [(1, 1), (2, 1), (7, 0), (9, 254)])) = true ∧
    satB (ltuWeak 0 1 1 none (emptySt 2)).2 (fill (ltuWeak 0 1 1 none (emptySt 2)).2 (vals [(1, 1), (2, 2), (3, 1), (5, 255)])) = true ∧
    satB (ltuW 0 1 1 none (emptySt 2)).2 (fill (ltuW 0 1 1 none (emptySt 2)).2 (vals [(1, 1), (2, 2), (7, 1), (9, 255)])) = false := by
  decide +kernel

/-- `divremW` without `d - 1 = r + g`. -/
def divremWeak (x d bq br : Nat) (act : Option Nat) (st : LSt) : (Nat × Nat) × LSt :=
  let s1 := allocRanged bq act st
  let s2 := allocRanged br act s1.2
  let s4 := mulW s1.1 d s2.2
  let s5 := addW s4.1 s2.1 s4.2
  let s6 := subW x s5.1 s5.2
  ((s1.1, s2.1), zeroW s6.1 act s6.2)

-- Inputs: wire 0 is `x = 7`, wire 1 is `d = 2`. Each 3-bit range check is a limb index and its
-- shifted index (`limb + 248`): wires 2, 4 (`q`), 10, 12 (`r`), 18, 20 (`g`). The forgery
-- `q = 2`, `r = 3` (`7 = 2 * 2 + 3`, `r ≥ d`).
theorem falsifier_divrem_remainder :
    satB (divremW 0 1 3 3 3 none (emptySt 2)).2 (fill (divremW 0 1 3 3 3 none (emptySt 2)).2
      (vals [(0, 7), (1, 2), (2, 3), (4, 251), (10, 1), (12, 249), (18, 0), (20, 248)])) = true ∧
    satB (divremWeak 0 1 3 3 none (emptySt 2)).2 (fill (divremWeak 0 1 3 3 none (emptySt 2)).2
      (vals [(0, 7), (1, 2), (2, 2), (4, 250), (10, 3), (12, 251)])) = true ∧
    satB (divremW 0 1 3 3 3 none (emptySt 2)).2 (fill (divremW 0 1 3 3 3 none (emptySt 2)).2
      (vals [(0, 7), (1, 2), (2, 2), (4, 250), (10, 3), (12, 251), (18, 0), (20, 248)])) = false := by
  decide +kernel

/-- `bitsW` without the recomposition check: booleans that need not be the bits of `x`. -/
def bitsWeak (w : Nat) (act : Option Nat) (st : LSt) : List Nat × LSt := boolsW act w st

-- Input: wire 0 is `x = 1`. The bit witnesses of `bitsW 0 2` are wires 1 and 6 (`bitsWeak 2`: the
-- same). The forgery: bits `(0, 1)`, booleans whose recomposition is `2`, not `x`.
theorem falsifier_bits_recomposition :
    satB (bitsW 0 2 none (emptySt 1)).2 (fill (bitsW 0 2 none (emptySt 1)).2 (vals [(0, 1), (1, 1), (6, 0)])) = true ∧
    satB (bitsWeak 2 none (emptySt 1)).2 (fill (bitsWeak 2 none (emptySt 1)).2 (vals [(0, 1), (1, 0), (6, 1)])) = true ∧
    (bitsWeak 2 none (emptySt 1)).1 = [1, 6] ∧
    satB (bitsW 0 2 none (emptySt 1)).2 (fill (bitsW 0 2 none (emptySt 1)).2 (vals [(0, 1), (1, 0), (6, 1)])) = false := by
  decide +kernel

end Dsig.Hypergraph.Weld
