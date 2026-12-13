import Dsig.DarkCoord.R1csCircuit

/-! # `Dsig.DarkCoord.R1csSubst` — renaming wires and fixing parameters of an R1CS tape

A `WireMap` sends each wire of a tape either to a constant or to a wire of another tape.
`substTape f t` rewrites every row and multiplication step of `t` through `f`; its rows hold at
`w` exactly when the rows of `t` hold at the pulled-back assignment `pull f w`
(`evalR1csTape_substTape`). Two uses:

* **Parameters.** A circuit whose first `k` wires are parameters is instantiated by fixing them to
  constants and moving every other wire down by `k` (`paramMap`, `instTape`): its rows hold at `w`
  exactly when the template's rows hold at `paramEnv vals w`, the assignment that is `vals` on the
  parameters and `w` shifted by `k` elsewhere (`evalR1csTape_instTape`). The statement then enters
  the tape as constants, as it did in a tape authored per statement.
* **Composition.** Placing several templates into one tape (`appendTape`) is satisfied exactly when
  each placed part is (`evalR1csTape_appendTape`).
-/

namespace Dsig.DarkCoord

open Dsig.Piop

set_option autoImplicit false

/-- Where a template wire goes: a constant, or a wire of the target tape. -/
abbrev WireMap := Nat → Sum Fp61 Nat

/-- The assignment of the template's wires that `f` and the target assignment `w` induce. -/
def pull (f : WireMap) (w : Nat → Fp61) : Nat → Fp61 := fun i =>
  match f i with
  | .inl v => v
  | .inr j => w j

/-- The constant part and the remaining (renamed) terms of `Σ c_i x_i` under `f`. -/
def substTerms (f : WireMap) : List (Nat × Fp61) → Fp61 × List (Nat × Fp61)
  | [] => (Fp61.ofNat 0, [])
  | (i, c) :: rest =>
    let r := substTerms f rest
    match f i with
    | .inl v => (CommRingOps.add (CommRingOps.mul c v) r.1, r.2)
    | .inr j => (r.1, (j, c) :: r.2)

def substLin (f : WireMap) (l : R1csLin) : R1csLin :=
  ⟨CommRingOps.add l.c0 (substTerms f l.terms).1, (substTerms f l.terms).2⟩

def substRow (f : WireMap) (r : R1csQuadRow) : R1csQuadRow :=
  ⟨substLin f r.a, substLin f r.b, substLin f r.c⟩

def substSeal (f : WireMap) (s : R1csSeal) : R1csSeal :=
  ⟨s.hdr.map (substLin f), s.bodyBits.map (substLin f), s.digest.map (substLin f)⟩

theorem substTerms_eval (f : WireMap) (w : Nat → Fp61) :
    ∀ ts : List (Nat × Fp61),
      CommRingOps.add (substTerms f ts).1 (evalR1csTerms w (substTerms f ts).2) =
        evalR1csTerms (pull f w) ts
  | [] => LawfulCommRing.add_zero _
  | (i, c) :: rest => by
    have ih := substTerms_eval f w rest
    simp only [substTerms, evalR1csTerms]
    cases hf : f i with
    | inl v =>
      simp only
      rw [LawfulCommRing.add_assoc, ih, show pull f w i = v by simp only [pull, hf]]
    | inr j =>
      simp only [evalR1csTerms]
      rw [← LawfulCommRing.add_assoc, LawfulCommRing.add_comm (substTerms f rest).1,
        LawfulCommRing.add_assoc, ih, show pull f w i = w j by simp only [pull, hf]]

theorem evalR1csLin_substLin (f : WireMap) (l : R1csLin) (w : Nat → Fp61) :
    evalR1csLin (substLin f l) w = evalR1csLin l (pull f w) := by
  simp only [substLin, evalR1csLin]
  rw [LawfulCommRing.add_assoc, substTerms_eval]

theorem evalR1csQuadRow_substRow (f : WireMap) (r : R1csQuadRow) (w : Nat → Fp61) :
    evalR1csQuadRow (substRow f r) w = evalR1csQuadRow r (pull f w) := by
  simp only [substRow, evalR1csQuadRow, evalR1csLin_substLin]

theorem evalR1csSeal_substSeal (f : WireMap) (s : R1csSeal) (w : Nat → Fp61) :
    evalR1csSeal (substSeal f s) w = evalR1csSeal s (pull f w) := by
  simp only [substSeal, evalR1csSeal, List.length_map, List.map_map]
  have hfn : (fun l => (evalR1csLin l w).val) ∘ substLin f = fun l => (evalR1csLin l (pull f w)).val := by
    funext l; simp [Function.comp, evalR1csLin_substLin]
  rw [hfn]

/-- The rows, seals and multiplication steps of `t` through `f`, with the target's base wires, wire
    count and depths given. -/
def substTape (f : WireMap) (t : R1csTape) (baseIds : List Nat) (numWires : Nat)
    (wireDepth : List Nat) : R1csTape :=
  { numTicks := t.numTicks, numOrders := t.numOrders, baseIds := baseIds, numWires := numWires,
    wireDepth := wireDepth,
    muls := t.muls.map fun m =>
      ⟨match f m.dst with | .inr j => j | .inl _ => m.dst, substLin f m.a, substLin f m.b, m.depth⟩
    rows := t.rows.map (substRow f)
    seals := t.seals.map (substSeal f) }

/-- **Substitution is sound and complete for satisfaction.** -/
theorem evalR1csTape_substTape (f : WireMap) (t : R1csTape) (baseIds : List Nat) (numWires : Nat)
    (wireDepth : List Nat) (w : Nat → Fp61) :
    evalR1csTape (substTape f t baseIds numWires wireDepth) w = evalR1csTape t (pull f w) := by
  simp only [evalR1csTape, substTape, List.all_map]
  congr 1
  · apply List.all_congr rfl; intro r; simp only [Function.comp, evalR1csQuadRow_substRow]
  · apply List.all_congr rfl; intro s; simp only [Function.comp, evalR1csSeal_substSeal]

/-! ## Parameters -/

/-- The first `vals.length` wires are fixed to `vals`; the others move down. -/
def paramMap (vals : List Fp61) : WireMap := fun i =>
  if i < vals.length then .inl (vals.getD i (Fp61.ofNat 0)) else .inr (i - vals.length)

/-- `vals` on the parameters, `w` shifted by their number elsewhere. -/
def paramEnv (vals : List Fp61) (w : Nat → Fp61) : Nat → Fp61 := fun i =>
  if i < vals.length then vals.getD i (Fp61.ofNat 0) else w (i - vals.length)

theorem pull_paramMap (vals : List Fp61) (w : Nat → Fp61) : pull (paramMap vals) w = paramEnv vals w := by
  funext i
  by_cases h : i < vals.length <;> simp only [pull, paramMap, paramEnv, h, ite_true, ite_false]

/-- The template `t` with its first `vals.length` wires fixed to `vals`. -/
def instTape (vals : List Fp61) (t : R1csTape) : R1csTape :=
  substTape (paramMap vals) t
    (t.baseIds.filterMap fun i => if i < vals.length then none else some (i - vals.length))
    (t.numWires - vals.length) (t.wireDepth.drop vals.length)

/-- **Instantiation**: the instantiated tape holds at `w` exactly when the template holds at
    `paramEnv vals w`. -/
theorem evalR1csTape_instTape (vals : List Fp61) (t : R1csTape) (w : Nat → Fp61) :
    evalR1csTape (instTape vals t) w = evalR1csTape t (paramEnv vals w) := by
  rw [instTape, evalR1csTape_substTape, pull_paramMap]

theorem paramEnv_lt {vals : List Fp61} {w : Nat → Fp61} {i : Nat} (h : i < vals.length) :
    paramEnv vals w i = vals.getD i (Fp61.ofNat 0) := by
  simp only [paramEnv, h, ite_true]

/-! ## Composition -/

/-- The rows and steps of `t₂` after those of `t₁`, with the target's bases, wires and depths. -/
def appendTape (t₁ t₂ : R1csTape) (baseIds : List Nat) (numWires : Nat) (wireDepth : List Nat) :
    R1csTape :=
  { numTicks := t₁.numTicks, numOrders := t₁.numOrders, baseIds := baseIds, numWires := numWires,
    wireDepth := wireDepth, muls := t₁.muls ++ t₂.muls, rows := t₁.rows ++ t₂.rows,
    seals := t₁.seals ++ t₂.seals }

theorem evalR1csTape_appendTape (t₁ t₂ : R1csTape) (baseIds : List Nat) (numWires : Nat)
    (wireDepth : List Nat) (w : Nat → Fp61) :
    evalR1csTape (appendTape t₁ t₂ baseIds numWires wireDepth) w =
      (evalR1csTape t₁ w && evalR1csTape t₂ w) := by
  simp only [evalR1csTape, appendTape, List.all_append]
  cases t₁.rows.all (fun row => evalR1csQuadRow row w) <;>
    cases t₂.rows.all (fun row => evalR1csQuadRow row w) <;>
    cases t₁.seals.all (fun s => evalR1csSeal s w) <;>
    cases t₂.seals.all (fun s => evalR1csSeal s w) <;> rfl

/-! ## Indexing parameter lists -/

theorem getD_append_left' {α : Type} {l₁ l₂ : List α} {i : Nat} {d : α} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_append_right' {α : Type} {l₁ l₂ : List α} {i : Nat} {d : α} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

theorem getD_map_ofNat {l : List Nat} {i : Nat} (h : i < l.length) :
    (l.map Fp61.ofNat).getD i (Fp61.ofNat 0) = Fp61.ofNat (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some,
    Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem length_flatMap_uniform {α β : Type} (f : β → List α) (k : Nat) :
    ∀ (L : List β), (∀ x ∈ L, (f x).length = k) → (L.flatMap f).length = k * L.length
  | [], _ => rfl
  | x :: xs, hL => by
    rw [List.flatMap_cons, List.length_append, hL x (List.mem_cons_self ..),
      length_flatMap_uniform f k xs (fun y hy => hL y (List.mem_cons_of_mem x hy)), List.length_cons,
      Nat.mul_succ, Nat.add_comm]

theorem getD_flatMap_uniform {α β : Type} (f : β → List α) (k : Nat) (d : α) (db : β) :
    ∀ (L : List β), (∀ x ∈ L, (f x).length = k) → ∀ i < L.length, ∀ j < k,
      (L.flatMap f).getD (k * i + j) d = (f (L.getD i db)).getD j d
  | [], _, i, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, hL, i, hi, j, hj => by
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, getD_append_left' (by rw [hL x (List.mem_cons_self ..)]; exact hj)]
      rfl
    | succ i =>
      rw [getD_append_right' (by rw [hL x (List.mem_cons_self ..)]; rw [Nat.mul_succ]; omega),
        hL x (List.mem_cons_self ..), show k * (i + 1) + j - k = k * i + j by rw [Nat.mul_succ]; omega,
        getD_flatMap_uniform f k d db xs (fun y hy => hL y (List.mem_cons_of_mem x hy)) i
          (by simp at hi; omega) j hj]
      rfl

/-! ## Composing templates

The batch auction's tape is a template per order placed `N` times, between a head and a tail
template; the instances are tied together by equalities between their interface wires.
`composeTape` places each part through its own map and adds one row `w a · 1 = w b` per link. -/

/-- The link row `w a · 1 = w b`. -/
def linkRow (l : Nat × Nat) : R1csQuadRow :=
  ⟨⟨Fp61.ofNat 0, [(l.1, Fp61.ofNat 1)]⟩, ⟨Fp61.ofNat 1, []⟩, ⟨Fp61.ofNat 0, [(l.2, Fp61.ofNat 1)]⟩⟩

theorem evalR1csQuadRow_linkRow (l : Nat × Nat) (w : Nat → Fp61) :
    evalR1csQuadRow (linkRow l) w = true ↔ w l.1 = w l.2 := by
  have hz : Fp61.ofNat 0 = (CommRingOps.zero : Fp61) := rfl
  have ho : Fp61.ofNat 1 = (CommRingOps.one : Fp61) := rfl
  simp only [evalR1csQuadRow, linkRow, evalR1csLin, evalR1csTerms, beq_iff_eq, hz, ho,
    LawfulCommRing.add_zero, LawfulCommRing.zero_add, LawfulCommRing.one_mul, LawfulCommRing.mul_one]

/-- The parts, each through its map, then the links. -/
def composeTape (parts : List (R1csTape × WireMap)) (links : List (Nat × Nat)) (baseIds : List Nat)
    (numWires : Nat) (wireDepth : List Nat) : R1csTape :=
  { numTicks := 0, numOrders := parts.length, baseIds := baseIds, numWires := numWires,
    wireDepth := wireDepth,
    muls := parts.flatMap fun p => (substTape p.2 p.1 [] 0 []).muls,
    rows := (parts.flatMap fun p => p.1.rows.map (substRow p.2)) ++ links.map linkRow,
    seals := parts.flatMap fun p => p.1.seals.map (substSeal p.2) }

/-- **Composition**: the composed tape holds at `w` exactly when every part holds at the
    assignment its map pulls back from `w`, and every link's two wires are equal. -/
theorem evalR1csTape_composeTape (parts : List (R1csTape × WireMap)) (links : List (Nat × Nat))
    (baseIds : List Nat) (numWires : Nat) (wireDepth : List Nat) (w : Nat → Fp61) :
    evalR1csTape (composeTape parts links baseIds numWires wireDepth) w = true ↔
      (∀ p ∈ parts, evalR1csTape p.1 (pull p.2 w) = true) ∧ ∀ l ∈ links, w l.1 = w l.2 := by
  simp only [evalR1csTape, composeTape, List.all_append, Bool.and_eq_true, List.all_eq_true,
    List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨hP, hL⟩, hS⟩
    refine ⟨fun p hp => ⟨fun r hr => ?_, fun s hs => ?_⟩,
      fun l hl => (evalR1csQuadRow_linkRow l w).mp (hL _ ⟨l, hl, rfl⟩)⟩
    · rw [← evalR1csQuadRow_substRow]; exact hP _ ⟨p, hp, r, hr, rfl⟩
    · rw [← evalR1csSeal_substSeal]; exact hS _ ⟨p, hp, s, hs, rfl⟩
  · rintro ⟨hP, hL⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨p, hp, r, hr, rfl⟩
      rw [evalR1csQuadRow_substRow]
      exact (hP p hp).1 r hr
    · rintro _ ⟨l, hl, rfl⟩
      exact (evalR1csQuadRow_linkRow l w).mpr (hL l hl)
    · rintro _ ⟨p, hp, s, hs, rfl⟩
      rw [evalR1csSeal_substSeal]
      exact (hP p hp).2 s hs

end Dsig.DarkCoord
