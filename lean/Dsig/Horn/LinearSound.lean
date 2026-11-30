import Dsig.Horn.LinearDescriptor

/-! # Soundness of the `linear` descriptor

`linearDescriptor_sound`: a satisfying assignment of `compileLinearDescriptor c` is a run of
`c.prog`. The run is the one the witness names, `firings c w` (the active rule and row of every
step, in row order): every firing is a ground instance of its rule whose persistent premises are
public EDB facts, and the firings take the public initial multiset to exactly the public final
one. -/
namespace Dsig.Horn.Linear

open Dsig.Ir
open Dsig.Piop
open Dsig.Datalog.Positive
open Dsig.Emit.Datalog (sumE termWf)

set_option autoImplicit false

abbrev D (c : LinearCircuit) : CanonicalDescriptor := compileLinearDescriptor c

/-! ## Field facts -/

theorem val_ofNat {n : Nat} (h : n < p61) : (Fp61.ofNat n).val = n := Nat.mod_eq_of_lt h
theorem ofNat_val (x : Fp61) : Fp61.ofNat x.val = x := Fp61.ext (Nat.mod_eq_of_lt x.isLt)
theorem zero_eq : (Fp61.ofNat 0 : Fp61) = CommRingOps.zero := rfl
theorem one_eq : (Fp61.ofNat 1 : Fp61) = CommRingOps.one := rfl
theorem one_ne_zero : (Fp61.ofNat 1 : Fp61) ≠ Fp61.ofNat 0 := by decide

theorem eq_of_sub {a b : Fp61} (h : CommRingOps.sub a b = Fp61.ofNat 0) : a = b :=
  LawfulCommRing.eq_of_sub_eq_zero h

theorem bit_of_bool {x : Fp61}
    (h : CommRingOps.mul x (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) x) CommRingOps.one) =
      Fp61.ofNat 0) : x = Fp61.ofNat 0 ∨ x = Fp61.ofNat 1 := by
  rw [LawfulCommRing.mul_one] at h
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h0 | h1
  · exact .inl h0
  · exact .inr (LawfulCommRing.eq_of_sub_eq_zero h1).symm

theorem val_eq_one {x : Fp61} : x.val = 1 ↔ x = Fp61.ofNat 1 :=
  ⟨fun h => Fp61.ext (by rw [h]; rfl), fun h => by rw [h]; rfl⟩

theorem val_ne_one_of_bit {x : Fp61} (hb : x = Fp61.ofNat 0 ∨ x = Fp61.ofNat 1) (h : x.val ≠ 1) :
    x = Fp61.ofNat 0 := hb.resolve_right (fun h1 => h (val_eq_one.2 h1))

theorem pow_lt_p61 {n : Nat} (hn : n ≤ 24) : 1 <<< n < p61 := by
  rw [Nat.one_shiftLeft]
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hn) (by unfold p61; decide)

theorem pow_le {n : Nat} (hn : n ≤ 24) : 1 <<< n ≤ 2 ^ 24 := by
  rw [Nat.one_shiftLeft]; exact Nat.pow_le_pow_right (by decide) hn

/-! ## Tables and columns -/

section Tables
variable (c : LinearCircuit)

theorem find_step : (D c).tables.find? (fun t => t.name == "step") = some (stepTable c) := rfl
theorem find_init : (D c).tables.find? (fun t => t.name == "init") = some (initTable c) := rfl
theorem find_final : (D c).tables.find? (fun t => t.name == "final") = some (finalTable c) := rfl
theorem find_edb : (D c).tables.find? (fun t => t.name == "edb") = some (edbTable c) := rfl
theorem find_rng : (D c).tables.find? (fun t => t.name == "rng") = some (rngTable c) := rfl

end Tables

theorem head_app {s t : String} {a : Char} (h : s.toList.head? = some a) : (s ++ t).toList.head? = some a := by
  rw [String.toList_append]; cases hs : s.toList with
  | nil => rw [hs] at h; cases h
  | cons x xs => rw [hs] at h; simpa using h

theorem find_of_all {s : String} {col : EmitColumn} (hc : col.name = s) : ∀ {l : List EmitColumn},
    (∀ x ∈ l, x.name = s → x = col) → col ∈ l → l.find? (fun x => x.name == s) = some col
  | [], _, hm => absurd hm List.not_mem_nil
  | x :: l, hall, hm => by
    by_cases hx : x.name = s
    · rw [List.find?_cons, show (x.name == s) = true from beq_iff_eq.mpr hx, hall x List.mem_cons_self hx]
    · rw [List.find?_cons, show (x.name == s) = false from beq_eq_false_iff_ne.mpr hx]
      refine find_of_all hc (fun y hy => hall y (List.mem_cons_of_mem _ hy)) ?_
      rcases List.mem_cons.mp hm with h | h
      · exact absurd (h ▸ hc) hx
      · exact h

/-- A column of a table whose kind is determined by its name evaluates as that kind. -/
theorem colAt {d : CanonicalDescriptor} {pub w : TableAssignment} {t : EmitTable} {s : String}
    {col : EmitColumn} (hc : col.name = s) (hu : ∀ x ∈ t.columns, x.name = s → x = col)
    (hm : col ∈ t.columns) (r : Nat) :
    evalEmitColAt (d := d) pub w t r s =
      match col with
      | .committed n => w t.name n r
      | .pubCol n => pub t.name n r
      | .preprocessedIndex _ => Fp61.ofNat r
      | .preprocessedValues _ vs => Fp61.ofNat (vs[r]?.getD 0) := by
  unfold evalEmitColAt
  rw [find_of_all hc hu hm]
  cases col <;> rfl

/-- The kind of column `x` agrees with the class of its first letter `a`. -/
def kindOk (isPub isPre : Char → Bool) (a : Char) : EmitColumn → Prop
  | .committed _ => isPub a = false ∧ isPre a = false
  | .pubCol _ => isPub a = true ∧ isPre a = false
  | .preprocessedIndex _ => isPre a = true
  | .preprocessedValues _ _ => False

/-- Kinds are told apart by the first letter of the name. -/
def Kinded (l : List EmitColumn) (isPub isPre : Char → Bool) : Prop :=
  ∀ x ∈ l, ∃ a, x.name.toList.head? = some a ∧ kindOk isPub isPre a x

theorem colAt_committed {d : CanonicalDescriptor} {pub w : TableAssignment} {t : EmitTable}
    {isPub isPre : Char → Bool} (hk : Kinded t.columns isPub isPre) {s : String}
    (hm : EmitColumn.committed s ∈ t.columns) (r : Nat) :
    evalEmitColAt (d := d) pub w t r s = w t.name s r := by
  refine colAt (col := .committed s) rfl (fun x hx hn => ?_) hm r
  obtain ⟨a, ha, hka⟩ := hk x hx
  obtain ⟨b, hb, hkb⟩ := hk _ hm
  have hab : a = b := by
    rw [hn] at ha; exact Option.some.inj (ha.symm.trans hb)
  subst hab
  cases x with
  | committed n => exact congrArg _ hn
  | pubCol n =>
    have h1 : isPub a = true := hka.1
    have h2 : isPub a = false := hkb.1
    exact absurd (h1.symm.trans h2) (by decide)
  | preprocessedIndex n =>
    have h1 : isPre a = true := hka
    have h2 : isPre a = false := hkb.2
    exact absurd (h1.symm.trans h2) (by decide)
  | preprocessedValues _ _ => exact hka.elim

theorem colAt_pub {d : CanonicalDescriptor} {pub w : TableAssignment} {t : EmitTable}
    {isPub isPre : Char → Bool} (hk : Kinded t.columns isPub isPre) {s : String}
    (hm : EmitColumn.pubCol s ∈ t.columns) (r : Nat) :
    evalEmitColAt (d := d) pub w t r s = pub t.name s r := by
  refine colAt (col := .pubCol s) rfl (fun x hx hn => ?_) hm r
  obtain ⟨a, ha, hka⟩ := hk x hx
  obtain ⟨b, hb, hkb⟩ := hk _ hm
  have hab : a = b := by
    rw [hn] at ha; exact Option.some.inj (ha.symm.trans hb)
  subst hab
  cases x with
  | committed n =>
    have h1 : isPub a = false := hka.1
    have h2 : isPub a = true := hkb.1
    exact absurd (h2.symm.trans h1) (by decide)
  | pubCol n => exact congrArg _ hn
  | preprocessedIndex n =>
    have h1 : isPre a = true := hka
    have h2 : isPre a = false := hkb.2
    exact absurd (h1.symm.trans h2) (by decide)
  | preprocessedValues _ _ => exact hka.elim

def stepPub (_ : Char) : Bool := false
def stepPre (a : Char) : Bool := a == 't'

theorem kinded_cols {f : Nat → String} {n : Nat} {a : Char} (hf : ∀ j, (f j).toList.head? = some a)
    {isPub isPre : Char → Bool} (hp : isPub a = false) (hq : isPre a = false) :
    Kinded (cols f n) isPub isPre := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨a, hf j, hp, hq⟩

theorem kinded_pcols {f : Nat → String} {n : Nat} {a : Char} (hf : ∀ j, (f j).toList.head? = some a)
    {isPub isPre : Char → Bool} (hp : isPub a = true) (hq : isPre a = false) :
    Kinded (pcols f n) isPub isPre := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨a, hf j, hp, hq⟩

theorem kinded_append {l₁ l₂ : List EmitColumn} {isPub isPre : Char → Bool}
    (h₁ : Kinded l₁ isPub isPre) (h₂ : Kinded l₂ isPub isPre) : Kinded (l₁ ++ l₂) isPub isPre :=
  fun x hx => (List.mem_append.1 hx).elim (h₁ x) (h₂ x)

theorem kinded_flatMap {f : Nat → List EmitColumn} {n : Nat} {isPub isPre : Char → Bool}
    (h : ∀ k, Kinded (f k) isPub isPre) : Kinded ((List.range n).flatMap f) isPub isPre := by
  intro x hx
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hx
  exact h k x hk

theorem kinded_one {x : EmitColumn} {a : Char} {isPub isPre : Char → Bool}
    (ha : x.name.toList.head? = some a)
    (hk : kindOk isPub isPre a x) : Kinded [x] isPub isPre := by
  intro y hy
  rw [List.mem_singleton.1 hy]
  exact ⟨a, ha, hk⟩

theorem kinded_cons {x : EmitColumn} {l : List EmitColumn} {isPub isPre : Char → Bool}
    (h₁ : Kinded [x] isPub isPre) (h₂ : Kinded l isPub isPre) : Kinded (x :: l) isPub isPre :=
  kinded_append h₁ h₂

theorem step_kinded (c : LinearCircuit) : Kinded (stepTable c).columns stepPub stepPre := by
  refine kinded_append (kinded_append (kinded_append (kinded_append (kinded_append
    (kinded_one (a := 't') rfl rfl) ?_) ?_) ?_) ?_) ?_
  · exact kinded_cols (a := 'r') (fun _ => head_app rfl) rfl rfl
  · exact kinded_cols (a := 'x') (fun _ => head_app rfl) rfl rfl
  · exact kinded_flatMap fun k => kinded_append
      (kinded_cons (kinded_one (a := 'e') (head_app rfl) ⟨rfl, rfl⟩)
        (kinded_one (a := 'e') (head_app rfl) ⟨rfl, rfl⟩))
      (kinded_cols (a := 'e') (fun _ => head_app (head_app (head_app rfl))) rfl rfl)
  · exact kinded_flatMap fun k => kinded_append
      (kinded_cons (kinded_one (a := 'c') (head_app rfl) ⟨rfl, rfl⟩)
        (kinded_cons (kinded_one (a := 'c') (head_app rfl) ⟨rfl, rfl⟩)
          (kinded_one (a := 'c') (head_app rfl) ⟨rfl, rfl⟩)))
      (kinded_cols (a := 'c') (fun _ => head_app (head_app (head_app rfl))) rfl rfl)
  · exact kinded_flatMap fun k => kinded_append
      (kinded_cons (kinded_one (a := 'p') (head_app rfl) ⟨rfl, rfl⟩)
        (kinded_one (a := 'p') (head_app rfl) ⟨rfl, rfl⟩))
      (kinded_cols (a := 'p') (fun _ => head_app (head_app (head_app rfl))) rfl rfl)

def initPub (a : Char) : Bool := a == 'i'
def finalPub (a : Char) : Bool := a == 'f'
def edbPub (a : Char) : Bool := a == 'd'
def noPre (_ : Char) : Bool := false
def rngPre (a : Char) : Bool := a == 'v'

theorem init_kinded (c : LinearCircuit) : Kinded (initTable c).columns initPub noPre :=
  kinded_append (kinded_cons (kinded_one (a := 'i') rfl ⟨rfl, rfl⟩) (kinded_one (a := 'i') rfl ⟨rfl, rfl⟩))
    (kinded_pcols (fun _ => head_app rfl) rfl rfl)

theorem final_kinded (c : LinearCircuit) : Kinded (finalTable c).columns finalPub noPre :=
  kinded_append (kinded_append (kinded_cons (kinded_one (a := 'f') rfl ⟨rfl, rfl⟩)
    (kinded_one (a := 'f') rfl ⟨rfl, rfl⟩)) (kinded_pcols (fun _ => head_app rfl) rfl rfl))
    (kinded_one (a := 'q') rfl ⟨rfl, rfl⟩)

theorem edb_kinded (c : LinearCircuit) : Kinded (edbTable c).columns edbPub noPre :=
  kinded_append (kinded_append (kinded_cons (kinded_one (a := 'd') rfl ⟨rfl, rfl⟩)
    (kinded_one (a := 'd') rfl ⟨rfl, rfl⟩)) (kinded_pcols (fun _ => head_app rfl) rfl rfl))
    (kinded_cols (a := 'm') (fun _ => head_app rfl) rfl rfl)

theorem rng_kinded (c : LinearCircuit) : Kinded (rngTable c).columns noPre rngPre :=
  kinded_cons (kinded_one (a := 'v') rfl rfl) (kinded_cols (a := 'n') (fun _ => head_app rfl) rfl rfl)

/-! ## The step table's environment -/

section Env
variable {c : LinearCircuit} (pub w : TableAssignment)

abbrev envS (r : Nat) : String → Fp61 := evalEmitColAt (d := D c) pub w (stepTable c) r

theorem envS_w {s : String} (hm : EmitColumn.committed s ∈ (stepTable c).columns) (r : Nat) :
    envS (c := c) pub w r s = w "step" s r :=
  colAt_committed (step_kinded c) hm r

theorem envS_t (r : Nat) : envS (c := c) pub w r "t" = Fp61.ofNat r := by
  refine colAt (col := .preprocessedIndex "t") rfl (fun x hx hn => ?_)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ List.mem_cons_self))))) r
  obtain ⟨a, ha, hka⟩ := step_kinded c x hx
  rw [hn] at ha
  have hat : a = 't' := Option.some.inj ha.symm
  subst hat
  cases x with
  | committed n => exact absurd hka.2 (by decide)
  | pubCol n => exact absurd hka.1 (by decide)
  | preprocessedIndex n => exact congrArg _ hn
  | preprocessedValues _ _ => exact hka.elim

end Env

theorem mem_cols {f : Nat → String} {n j : Nat} (h : j < n) : EmitColumn.committed (f j) ∈ cols f n :=
  List.mem_map.2 ⟨j, List.mem_range.2 h, rfl⟩

section Mem
variable {c : LinearCircuit}

theorem mem_r {i : Nat} (hi : i < c.prog.rules.length) : EmitColumn.committed (rCol i) ∈ (stepTable c).columns :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (mem_cols hi)))))

theorem mem_x {v : Nat} (hv : v < c.vars) : EmitColumn.committed (xCol v) ∈ (stepTable c).columns :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (mem_cols hv))))

theorem mem_e {k : Nat} (hk : k < c.persSlots) {x : EmitColumn}
    (hx : x ∈ [EmitColumn.committed (eCol k), .committed (erCol k)] ++ cols (eaCol k) c.prog.width) :
    x ∈ (stepTable c).columns :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hx⟩)))

theorem mem_c {k : Nat} (hk : k < c.consSlots) {x : EmitColumn}
    (hx : x ∈ [EmitColumn.committed (cCol k), .committed (crCol k), .committed (cqCol k)] ++
      cols (caCol k) c.prog.width) : x ∈ (stepTable c).columns :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hx⟩))

theorem mem_p {k : Nat} (hk : k < c.prodSlots) {x : EmitColumn}
    (hx : x ∈ [EmitColumn.committed (pCol k), .committed (prCol k)] ++ cols (paCol k) c.prog.width) :
    x ∈ (stepTable c).columns :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hx⟩)

end Mem

/-! ## Gates -/

section Gates
variable {c : LinearCircuit} {pub w : TableAssignment}

theorem gate_zero (h : Sat (D c) pub w) {g : EmitPolyGate} (hg : g ∈ (D c).polyGates)
    (ht : g.table = "step") {r : Nat} (hr : r < 1 <<< c.logSteps) :
    evalEmitExpr (envS (c := c) pub w r) g.expr = Fp61.ofNat 0 := by
  have hs := h.1 g hg
  unfold polyGateSat at hs
  rw [ht, find_step] at hs
  exact eq_of_beq (List.all_eq_true.mp hs r (List.mem_range.mpr hr))

theorem guarded_eval {env : String → Fp61} {nm sel : String} {e : EmitExpr}
    (h : evalEmitExpr env (guarded nm sel e).expr = Fp61.ofNat 0) (hs : env sel = Fp61.ofNat 1) :
    evalEmitExpr env e = Fp61.ofNat 0 := by
  change CommRingOps.mul (env sel) (CommRingOps.mul (evalEmitExpr env e) CommRingOps.one) = _ at h
  rw [hs, LawfulCommRing.mul_one, one_eq, LawfulCommRing.one_mul] at h
  exact h

theorem eval_sub_col {env : String → Fp61} {x : String} {e : EmitExpr}
    (h : evalEmitExpr env (.sub (.col x) e) = Fp61.ofNat 0) : env x = evalEmitExpr env e :=
  eq_of_sub h

theorem mem_bool {g : EmitPolyGate} (hg : g ∈ boolGates c) : g ∈ (D c).polyGates :=
  List.mem_append_left _ (List.mem_append_left _ hg)

theorem mem_flag {g : EmitPolyGate} (hg : g ∈ flagGates c) : g ∈ (D c).polyGates :=
  List.mem_append_left _ (List.mem_append_right _ hg)

theorem mem_rule {i : Nat} (hi : i < c.prog.rules.length) {g : EmitPolyGate}
    (hg : g ∈ ruleGates c.prog.width i (c.prog.rules.get ⟨i, hi⟩)) : g ∈ (D c).polyGates :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨i, hi⟩, List.mem_finRange _, hg⟩)

theorem bit_step (h : Sat (D c) pub w) {g : EmitPolyGate} (hg : g ∈ boolGates c) {col nm : String}
    (hgc : g = mkBoolGate nm "step" col) (hm : EmitColumn.committed col ∈ (stepTable c).columns)
    {r : Nat} (hr : r < 1 <<< c.logSteps) :
    w "step" col r = Fp61.ofNat 0 ∨ w "step" col r = Fp61.ofNat 1 := by
  have hz := gate_zero h (mem_bool hg) (by rw [hgc]; rfl) hr
  rw [hgc] at hz
  rw [← envS_w pub w hm r]
  exact bit_of_bool hz

theorem r_bit (h : Sat (D c) pub w) {i : Nat} (hi : i < c.prog.rules.length) {r : Nat}
    (hr : r < 1 <<< c.logSteps) :
    w "step" (rCol i) r = Fp61.ofNat 0 ∨ w "step" (rCol i) r = Fp61.ofNat 1 :=
  bit_step h (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))) rfl (mem_r hi) hr

theorem evalEmitAdd_zero {env : String → Fp61} :
    ∀ xs : List EmitExpr, (∀ x ∈ xs, evalEmitExpr env x = Fp61.ofNat 0) → evalEmitAdd env xs = Fp61.ofNat 0
  | [], _ => rfl
  | x :: xs, hx => by
    show CommRingOps.add (evalEmitExpr env x) (evalEmitAdd env xs) = _
    rw [hx x List.mem_cons_self, evalEmitAdd_zero xs (fun y hy => hx y (List.mem_cons_of_mem _ hy)),
      zero_eq, LawfulCommRing.add_zero]

theorem eval_sumE_zero {env : String → Fp61} (xs : List EmitExpr)
    (hx : ∀ x ∈ xs, evalEmitExpr env x = Fp61.ofNat 0) : evalEmitExpr env (sumE xs) = Fp61.ofNat 0 := by
  match xs, hx with
  | [], _ => rfl
  | [x], hx => exact hx x List.mem_cons_self
  | x :: y :: zs, hx => exact evalEmitAdd_zero _ hx

/-- On a row where no rule is selected, a flag whose idle gate holds is `0`. -/
theorem idle_flag (h : Sat (D c) pub w) {nm flag : String} (hg : idleGate c nm flag ∈ flagGates c)
    (hm : EmitColumn.committed flag ∈ (stepTable c).columns) {r : Nat} (hr : r < 1 <<< c.logSteps)
    (hnone : ∀ i < c.prog.rules.length, (w "step" (rCol i) r).val ≠ 1) :
    w "step" flag r = Fp61.ofNat 0 := by
  have hz := gate_zero h (mem_flag hg) rfl hr
  change CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (evalEmitExpr (envS (c := c) pub w r) (selSum c)))
    (CommRingOps.mul (envS (c := c) pub w r flag) CommRingOps.one) = _ at hz
  have hs : evalEmitExpr (envS (c := c) pub w r) (selSum c) = Fp61.ofNat 0 := by
    refine eval_sumE_zero _ fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi' := List.mem_range.1 hi
    show envS (c := c) pub w r (rCol i) = _
    rw [envS_w pub w (mem_r hi')]
    exact val_ne_one_of_bit (r_bit h hi' hr) (hnone i hi')
  rw [hs, LawfulCommRing.mul_one, zero_eq, LawfulCommRing.sub_zero, one_eq, LawfulCommRing.one_mul] at hz
  rw [← envS_w pub w hm r]
  exact hz

/-- Under `r{i} = 1`, a flag whose shape gate holds is `1` or `0` as rule `i` uses the slot. -/
theorem shape_flag (h : Sat (D c) pub w) {i : Nat} (hi : i < c.prog.rules.length) {nm flag : String}
    {used : Bool} (hg : shapeGate i nm flag used ∈ flagGates c)
    (hm : EmitColumn.committed flag ∈ (stepTable c).columns) {r : Nat} (hr : r < 1 <<< c.logSteps)
    (hsel : w "step" (rCol i) r = Fp61.ofNat 1) :
    w "step" flag r = Fp61.ofNat (if used then 1 else 0) := by
  have hz := guarded_eval (gate_zero h (mem_flag hg) rfl hr) (by rw [envS_w pub w (mem_r hi)]; exact hsel)
  rw [← envS_w pub w hm r]
  exact eval_sub_col hz

end Gates

/-! ## Rows -/

/-- The fact a slot holds. -/
def slotFact (c : LinearCircuit) (w : TableAssignment) (rel : String) (arg : Nat → String) (r : Nat) : Fact :=
  ((w "step" rel r).val, (List.range c.prog.width).map fun j => (w "step" (arg j) r).val)

/-- The tokens row `r` consumes, with the births it names. -/
def consTok (c : LinearCircuit) (w : TableAssignment) (r : Nat) : List (Fact × Nat) :=
  (List.range c.consSlots).filterMap fun k =>
    if (w "step" (cCol k) r).val = 1 then some (slotFact c w (crCol k) (caCol k) r, (w "step" (cqCol k) r).val)
    else none

/-- The facts row `r` produces. -/
def prodFacts (c : LinearCircuit) (w : TableAssignment) (r : Nat) : List Fact :=
  (List.range c.prodSlots).filterMap fun k =>
    if (w "step" (pCol k) r).val = 1 then some (slotFact c w (prCol k) (paCol k) r) else none

/-- The persistent facts row `r` reads. -/
def persRow (c : LinearCircuit) (w : TableAssignment) (r : Nat) : List Fact :=
  (List.range c.persSlots).filterMap fun k =>
    if (w "step" (eCol k) r).val = 1 then some (slotFact c w (erCol k) (eaCol k) r) else none

theorem filterMap_prefix {β : Type} (F : Nat → β) (flag : Nat → Prop) [DecidablePred flag] :
    ∀ n m, m ≤ n → (∀ k < n, flag k ↔ k < m) →
      (List.range n).filterMap (fun k => if flag k then some (F k) else none) = (List.range m).map F
  | 0, m, hm, _ => by rw [Nat.le_zero.1 hm]; rfl
  | n + 1, m, hm, hf => by
    rw [List.range_succ, List.filterMap_append]
    by_cases hmn : m = n + 1
    · subst hmn
      rw [filterMap_prefix F flag n n (Nat.le_refl n) (fun k hk => by
        rw [hf k (by omega)]; omega)]
      have : flag n := (hf n (by omega)).2 (by omega)
      simp [this, List.range_succ]
    · rw [filterMap_prefix F flag n m (by omega) (fun k hk => hf k (by omega))]
      have : ¬ flag n := fun h => absurd ((hf n (by omega)).1 h) (by omega)
      simp [this]

theorem range_map_get {β γ : Type} (l : List β) (f : β → γ) (G : Nat → γ)
    (hG : ∀ k (hk : k < l.length), G k = f (l.get ⟨k, hk⟩)) : (List.range l.length).map G = l.map f := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact hG k (by simpa using h1)

/-! ## Well-formedness -/

theorem wf_rule {c : LinearCircuit} (hwf : c.wf = true) {r : LRule} (hr : r ∈ c.prog.rules) :
    (∀ a ∈ r.pers, atomWf c a = true) ∧ (∀ a ∈ r.cons, atomWf c a = true) ∧
      (∀ a ∈ r.prod, atomWf c a = true) ∧ r.pers.length ≤ c.persSlots ∧ r.cons.length ≤ c.consSlots ∧
      r.prod.length ≤ c.prodSlots := by
  simp only [LinearCircuit.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨⟨⟨⟨hp, hc⟩, hd⟩, h1⟩, h2⟩, h3⟩ := hwf.1.1.1.1.1 r hr
  exact ⟨hp, hc, hd, h1, h2, h3⟩

theorem wf_logs {c : LinearCircuit} (hwf : c.wf = true) :
    c.logSteps ≤ 24 ∧ c.logIo ≤ 24 ∧ c.logEdb ≤ 24 ∧ c.logRange ≤ 24 := by
  simp only [LinearCircuit.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  exact ⟨hwf.1.1.1.1.2.2, hwf.1.1.1.2.2, hwf.1.1.2.2, hwf.1.2.2⟩

theorem atomWf_rel {c : LinearCircuit} {a : Atom} (ha : atomWf c a = true) : a.rel < p61 := by
  simp only [atomWf, Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1.1

theorem termAt_wf {c : LinearCircuit} {a : Atom} (ha : atomWf c a = true) (j : Nat) :
    termWf c.vars (a.termAt j) = true := by
  simp only [atomWf, Bool.and_eq_true, List.all_eq_true] at ha
  unfold Atom.termAt
  rw [List.getD_eq_getElem?_getD]
  cases hj : a.args[j]? with
  | none => exact decide_eq_true (by unfold p61; omega)
  | some t => exact ha.2 t (List.mem_of_getElem? hj)

section Slots
variable {c : LinearCircuit} {pub w : TableAssignment}

theorem eval_term {t : Term} (ht : termWf c.vars t = true) (r : Nat) :
    evalEmitExpr (envS (c := c) pub w r) (termExpr t) = Fp61.ofNat (t.eval (envOf w r)) := by
  cases t with
  | const n => rfl
  | var v =>
    show envS (c := c) pub w r (xCol v) = _
    rw [envS_w pub w (mem_x (of_decide_eq_true ht)) r]
    exact (ofNat_val _).symm

theorem term_lt {t : Term} (ht : termWf c.vars t = true) (r : Nat) : t.eval (envOf w r) < p61 := by
  cases t with
  | const n => exact of_decide_eq_true ht
  | var v => exact (w "step" (xCol v) r).isLt

/-- Under `r{i} = 1`, a slot whose atom gates hold holds the atom under the row's variables. -/
theorem atom_slot (h : Sat (D c) pub w) {i : Nat} (hi : i < c.prog.rules.length) {a : Atom}
    (ha : atomWf c a = true) {tag rel : String} {arg : Nat → String}
    (hg : ∀ g ∈ atomGates c.prog.width i tag rel arg a, g ∈ (D c).polyGates)
    (hmr : EmitColumn.committed rel ∈ (stepTable c).columns)
    (hma : ∀ j < c.prog.width, EmitColumn.committed (arg j) ∈ (stepTable c).columns)
    {r : Nat} (hr : r < 1 <<< c.logSteps) (hsel : w "step" (rCol i) r = Fp61.ofNat 1) :
    slotFact c w rel arg r = a.ground c.prog.width (envOf w r) := by
  have hs : envS (c := c) pub w r (rCol i) = Fp61.ofNat 1 := by rw [envS_w pub w (mem_r hi)]; exact hsel
  have gz := fun {g : EmitPolyGate} (hgm : g ∈ atomGates c.prog.width i tag rel arg a) =>
    gate_zero h (hg g hgm) (by
      simp only [atomGates, guarded, List.mem_cons, List.mem_map, List.mem_range] at hgm
      rcases hgm with rfl | ⟨_, _, rfl⟩ <;> rfl) hr
  have hrel := eval_sub_col (guarded_eval (gz List.mem_cons_self) hs)
  rw [envS_w pub w hmr] at hrel
  unfold slotFact Atom.ground
  rw [hrel]
  congr 1
  · exact val_ofNat (atomWf_rel ha)
  · refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    have he := eval_sub_col (guarded_eval (gz (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, hj, rfl⟩))) hs)
    rw [envS_w pub w (hma j hj'), eval_term (termAt_wf ha j)] at he
    rw [he, val_ofNat (term_lt (termAt_wf ha j) r)]

end Slots

/-! ## The rows' events -/

section RowEvents
variable {c : LinearCircuit} {pub w : TableAssignment}

theorem activeRule_none {r : Nat} (h : activeRule c w r = none) :
    ∀ i < c.prog.rules.length, (w "step" (rCol i) r).val ≠ 1 := by
  intro i hi h1
  have := List.find?_eq_none.1 h i (List.mem_range.2 hi)
  simp [h1] at this

theorem activeRule_some {r i : Nat} (h : activeRule c w r = some i) :
    i < c.prog.rules.length ∧ w "step" (rCol i) r = Fp61.ofNat 1 :=
  ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), val_eq_one.1 (by simpa using List.find?_some h)⟩

theorem idle_cons (h : Sat (D c) pub w) {r : Nat} (hr : r < 1 <<< c.logSteps)
    (hnone : activeRule c w r = none) {k : Nat} (hk : k < c.consSlots) :
    (w "step" (cCol k) r).val ≠ 1 := by
  rw [idle_flag h (nm := s!"idle_c{k}")
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))))
    (mem_c hk (List.mem_append_left _ List.mem_cons_self)) hr (activeRule_none hnone)]
  decide

theorem flag_cons (h : Sat (D c) pub w) {i : Nat} (hi : i < c.prog.rules.length) {r : Nat}
    (hr : r < 1 <<< c.logSteps) (hsel : w "step" (rCol i) r = Fp61.ofNat 1) {k : Nat} (hk : k < c.consSlots) :
    (w "step" (cCol k) r).val = 1 ↔ k < (c.prog.rules.get ⟨i, hi⟩).cons.length := by
  have hf := shape_flag h hi (nm := s!"g{i}_c{k}") (flag := cCol k)
    (used := decide (k < (c.prog.rules.get ⟨i, hi⟩).cons.length))
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨i, hi⟩, List.mem_finRange _,
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))⟩))
    (mem_c hk (List.mem_append_left _ List.mem_cons_self)) hr hsel
  rw [hf]
  by_cases hl : k < (c.prog.rules.get ⟨i, hi⟩).cons.length
  · simp only [hl, decide_true, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ => rfl⟩
  · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h0 => absurd h0 (by decide), fun h => h.elim⟩

theorem slot_cons (h : Sat (D c) pub w) (hwf : c.wf = true) {i : Nat} (hi : i < c.prog.rules.length) {r : Nat}
    (hr : r < 1 <<< c.logSteps) (hsel : w "step" (rCol i) r = Fp61.ofNat 1) {k : Nat}
    (hk : k < (c.prog.rules.get ⟨i, hi⟩).cons.length) :
    slotFact c w (crCol k) (caCol k) r =
      ((c.prog.rules.get ⟨i, hi⟩).cons.get ⟨k, hk⟩).ground c.prog.width (envOf w r) := by
  obtain ⟨hp, hc, hd, h1, h2, h3⟩ := wf_rule hwf (List.get_mem c.prog.rules ⟨i, hi⟩)
  have hks : k < c.consSlots := by omega
  exact atom_slot h hi (hc _ (List.get_mem _ _))
    (fun g hg => mem_rule hi (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨k, hk⟩, List.mem_finRange _, hg⟩))))
    (mem_c hks (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))) (fun j hj => mem_c hks (List.mem_append_right _ (mem_cols hj))) hr hsel

theorem idle_prod (h : Sat (D c) pub w) {r : Nat} (hr : r < 1 <<< c.logSteps)
    (hnone : activeRule c w r = none) {k : Nat} (hk : k < c.prodSlots) :
    (w "step" (pCol k) r).val ≠ 1 := by
  rw [idle_flag h (nm := s!"idle_p{k}")
    (List.mem_append_left _ (List.mem_append_right _ ( (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))))
    (mem_p hk (List.mem_append_left _ List.mem_cons_self)) hr (activeRule_none hnone)]
  decide

theorem flag_prod (h : Sat (D c) pub w) {i : Nat} (hi : i < c.prog.rules.length) {r : Nat}
    (hr : r < 1 <<< c.logSteps) (hsel : w "step" (rCol i) r = Fp61.ofNat 1) {k : Nat} (hk : k < c.prodSlots) :
    (w "step" (pCol k) r).val = 1 ↔ k < (c.prog.rules.get ⟨i, hi⟩).prod.length := by
  have hf := shape_flag h hi (nm := s!"g{i}_p{k}") (flag := pCol k)
    (used := decide (k < (c.prog.rules.get ⟨i, hi⟩).prod.length))
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨i, hi⟩, List.mem_finRange _,
      List.mem_append_right _ ( (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))⟩))
    (mem_p hk (List.mem_append_left _ List.mem_cons_self)) hr hsel
  rw [hf]
  by_cases hl : k < (c.prog.rules.get ⟨i, hi⟩).prod.length
  · simp only [hl, decide_true, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ => rfl⟩
  · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h0 => absurd h0 (by decide), fun h => h.elim⟩

theorem slot_prod (h : Sat (D c) pub w) (hwf : c.wf = true) {i : Nat} (hi : i < c.prog.rules.length) {r : Nat}
    (hr : r < 1 <<< c.logSteps) (hsel : w "step" (rCol i) r = Fp61.ofNat 1) {k : Nat}
    (hk : k < (c.prog.rules.get ⟨i, hi⟩).prod.length) :
    slotFact c w (prCol k) (paCol k) r =
      ((c.prog.rules.get ⟨i, hi⟩).prod.get ⟨k, hk⟩).ground c.prog.width (envOf w r) := by
  obtain ⟨hp, hc, hd, h1, h2, h3⟩ := wf_rule hwf (List.get_mem c.prog.rules ⟨i, hi⟩)
  have hks : k < c.prodSlots := by omega
  exact atom_slot h hi (hd _ (List.get_mem _ _))
    (fun g hg => mem_rule hi (List.mem_append_right _ ( (List.mem_flatMap.2 ⟨⟨k, hk⟩, List.mem_finRange _, hg⟩))))
    (mem_p hks (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))) (fun j hj => mem_p hks (List.mem_append_right _ (mem_cols hj))) hr hsel

theorem idle_pers (h : Sat (D c) pub w) {r : Nat} (hr : r < 1 <<< c.logSteps)
    (hnone : activeRule c w r = none) {k : Nat} (hk : k < c.persSlots) :
    (w "step" (eCol k) r).val ≠ 1 := by
  rw [idle_flag h (nm := s!"idle_e{k}")
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))))
    (mem_e hk (List.mem_append_left _ List.mem_cons_self)) hr (activeRule_none hnone)]
  decide

theorem flag_pers (h : Sat (D c) pub w) {i : Nat} (hi : i < c.prog.rules.length) {r : Nat}
    (hr : r < 1 <<< c.logSteps) (hsel : w "step" (rCol i) r = Fp61.ofNat 1) {k : Nat} (hk : k < c.persSlots) :
    (w "step" (eCol k) r).val = 1 ↔ k < (c.prog.rules.get ⟨i, hi⟩).pers.length := by
  have hf := shape_flag h hi (nm := s!"g{i}_e{k}") (flag := eCol k)
    (used := decide (k < (c.prog.rules.get ⟨i, hi⟩).pers.length))
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨i, hi⟩, List.mem_finRange _,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))⟩))
    (mem_e hk (List.mem_append_left _ List.mem_cons_self)) hr hsel
  rw [hf]
  by_cases hl : k < (c.prog.rules.get ⟨i, hi⟩).pers.length
  · simp only [hl, decide_true, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ => rfl⟩
  · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h0 => absurd h0 (by decide), fun h => h.elim⟩

theorem slot_pers (h : Sat (D c) pub w) (hwf : c.wf = true) {i : Nat} (hi : i < c.prog.rules.length) {r : Nat}
    (hr : r < 1 <<< c.logSteps) (hsel : w "step" (rCol i) r = Fp61.ofNat 1) {k : Nat}
    (hk : k < (c.prog.rules.get ⟨i, hi⟩).pers.length) :
    slotFact c w (erCol k) (eaCol k) r =
      ((c.prog.rules.get ⟨i, hi⟩).pers.get ⟨k, hk⟩).ground c.prog.width (envOf w r) := by
  obtain ⟨hp, hc, hd, h1, h2, h3⟩ := wf_rule hwf (List.get_mem c.prog.rules ⟨i, hi⟩)
  have hks : k < c.persSlots := by omega
  exact atom_slot h hi (hp _ (List.get_mem _ _))
    (fun g hg => mem_rule hi (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨k, hk⟩, List.mem_finRange _, hg⟩))))
    (mem_e hks (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))) (fun j hj => mem_e hks (List.mem_append_right _ (mem_cols hj))) hr hsel

theorem row_idle (h : Sat (D c) pub w) {r : Nat} (hr : r < 1 <<< c.logSteps)
    (hnone : activeRule c w r = none) : consTok c w r = [] ∧ prodFacts c w r = [] := by
  refine ⟨List.filterMap_eq_nil_iff.2 fun k hk => ?_, List.filterMap_eq_nil_iff.2 fun k hk => ?_⟩
  · simp [idle_cons h hr hnone (List.mem_range.1 hk)]
  · simp [idle_prod h hr hnone (List.mem_range.1 hk)]

theorem row_active (h : Sat (D c) pub w) (hwf : c.wf = true) {r i : Nat} (hr : r < 1 <<< c.logSteps)
    (ha : activeRule c w r = some i) :
    ∃ hi : i < c.prog.rules.length,
      (consTok c w r).map Prod.fst = (c.prog.rules.get ⟨i, hi⟩).cons.map (Atom.ground c.prog.width (envOf w r)) ∧
      prodFacts c w r = (c.prog.rules.get ⟨i, hi⟩).prod.map (Atom.ground c.prog.width (envOf w r)) ∧
      persRow c w r = (c.prog.rules.get ⟨i, hi⟩).pers.map (Atom.ground c.prog.width (envOf w r)) := by
  obtain ⟨hi, hsel⟩ := activeRule_some ha
  obtain ⟨-, -, -, h1, h2, h3⟩ := wf_rule hwf (List.get_mem c.prog.rules ⟨i, hi⟩)
  refine ⟨hi, ?_, ?_, ?_⟩
  · unfold consTok
    rw [filterMap_prefix _ _ _ _ h2 (fun k hk => flag_cons h hi hr hsel hk), List.map_map]
    exact range_map_get _ _ _ fun k hk => slot_cons h hwf hi hr hsel hk
  · unfold prodFacts
    rw [filterMap_prefix _ _ _ _ h3 (fun k hk => flag_prod h hi hr hsel hk)]
    exact range_map_get _ _ _ fun k hk => slot_prod h hwf hi hr hsel hk
  · unfold persRow
    rw [filterMap_prefix _ _ _ _ h1 (fun k hk => flag_pers h hi hr hsel hk)]
    exact range_map_get _ _ _ fun k hk => slot_pers h hwf hi hr hsel hk

end RowEvents

/-! ## List regrouping -/

section Lists
variable {α β γ : Type}

theorem filterMap_flatMap (f : α → Option β) : ∀ l : List α, l.filterMap f = l.flatMap fun a => (f a).toList
  | [] => rfl
  | a :: l => by
    rw [List.filterMap_cons, List.flatMap_cons, filterMap_flatMap f l]
    cases f a <;> rfl

theorem filter_map_filterMap (p : α → Bool) (f : α → β) : ∀ l : List α,
    (l.filter p).map f = l.filterMap fun a => if p a then some (f a) else none
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons, List.filterMap_cons]
    cases hp : p a <;> simp [filter_map_filterMap p f l]

theorem flatMap_append_perm (A B : α → List β) : ∀ l : List α,
    (l.flatMap fun a => A a ++ B a).Perm (l.flatMap A ++ l.flatMap B)
  | [] => .refl _
  | a :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine ((flatMap_append_perm A B l).append_left (B a)).trans ?_
    exact List.perm_append_comm_assoc _ _ _

theorem flatMap_swap (F : α → β → List γ) (rs : List β) : ∀ ks : List α,
    (ks.flatMap fun k => rs.flatMap fun r => F k r).Perm (rs.flatMap fun r => ks.flatMap fun k => F k r)
  | [] => by simp
  | k :: ks => by
    simp only [List.flatMap_cons]
    exact ((flatMap_swap F rs ks).append_left _).trans (flatMap_append_perm _ _ rs).symm

theorem flatMap_congr_mem {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      flatMap_congr_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem flatMap_empty : ∀ l : List α, l.flatMap (fun _ => ([] : List β)) = []
  | [] => rfl
  | _ :: l => flatMap_empty l

end Lists

/-! ## What a LinMem bus collects -/

section Collect
variable {d : CanonicalDescriptor} {pub w : TableAssignment}

/-- The tuples of the rows of a term's table whose multiplicity is `1`. -/
def tupsOf (d : CanonicalDescriptor) (pub w : TableAssignment) (t : EmitLinMemTerm) : List (List Fp61) :=
  match d.tables.find? (fun x => x.name == t.table) with
  | some T => ((List.range (1 <<< T.logRows)).filter fun r =>
      evalEmitExpr (evalEmitColAt (d := d) pub w T r) t.multiplicity == Fp61.ofNat 1).map fun r =>
        evalEmitTuple (evalEmitColAt (d := d) pub w T r) t.tuple
  | none => []

theorem termCollect_eq {t : EmitLinMemTerm} {tups : List (List Fp61)}
    (h : linmemTermCollect d pub w t = some tups) : tups = tupsOf d pub w t := by
  unfold linmemTermCollect at h
  unfold tupsOf
  cases hT : d.tables.find? (fun x => x.name == t.table) with
  | none => rw [hT] at h; cases h
  | some T =>
    rw [hT] at h
    simp only at h ⊢
    split at h
    · exact (Option.some.inj h).symm
    · cases h

theorem collect_eq (op : String) : ∀ (terms : List EmitLinMemTerm) (all : List (List Fp61)),
    collectLinMemOp d pub w op terms = some all →
      all = terms.flatMap fun t => if t.op == op then tupsOf d pub w t else []
  | [], all, h => by simp only [collectLinMemOp, Option.some.injEq] at h; subst h; rfl
  | t :: rest, all, h => by
    unfold collectLinMemOp at h
    cases h1 : linmemTermCollect d pub w t with
    | none => rw [h1] at h; cases h
    | some tups =>
      cases h2 : collectLinMemOp d pub w op rest with
      | none => rw [h1, h2] at h; cases h
      | some restTups =>
        rw [h1, h2] at h
        rw [List.flatMap_cons, ← collect_eq op rest restTups h2, ← termCollect_eq h1]
        by_cases hop : t.op == op
        · simp only [hop, ↓reduceIte, Option.some.injEq] at h ⊢; exact h.symm
        · simp only [hop, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, List.nil_append] at h ⊢
          exact h.symm

end Collect

/-! ## The bus, decoded -/

/-- A bus tuple `(rel, args…, birth)` as a token. -/
def dec (l : List Fp61) : Fact × Nat :=
  (((l.head?.getD (Fp61.ofNat 0)).val, l.tail.dropLast.map Fp61.val), (l.getLast?.getD (Fp61.ofNat 0)).val)

theorem dec_tup (x z : Fp61) (ys : List Fp61) : dec (x :: ys ++ [z]) = ((x.val, ys.map Fp61.val), z.val) := by
  unfold dec
  rw [List.getLast?_concat, List.cons_append]
  simp

theorem eval_tup (env : String → Fp61) (rel : String) (arg : Nat → String) (w : Nat) (e : EmitExpr) :
    evalEmitTuple env (tup rel arg w [e]) = env rel :: ((List.range w).map fun j => env (arg j)) ++ [evalEmitExpr env e] := by
  simp [evalEmitTuple, tup, List.map_append]
  exact ⟨rfl, fun _ _ => rfl⟩

theorem beq_one (x : Fp61) : (x == Fp61.ofNat 1) = decide (x.val = 1) :=
  Bool.eq_iff_iff.2 (by show (x.val == 1) = true ↔ _; simp)

theorem val_add_one (r : Nat) (hr : r + 1 < p61) :
    (evalEmitExpr (fun _ => Fp61.ofNat r) (.const 0) : Fp61) = Fp61.ofNat 0 ∧
      (CommRingOps.add (Fp61.ofNat r) (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero)).val = r + 1 := by
  refine ⟨rfl, ?_⟩
  change (((r % p61) + ((1 % p61 + 0) % p61)) % p61) = r + 1
  rw [Nat.mod_eq_of_lt (by omega : r < p61), Nat.mod_eq_of_lt (by unfold p61; omega : 1 < p61)]
  simp only [Nat.add_zero, Nat.mod_eq_of_lt (by unfold p61; omega : 1 < p61)]
  exact Nat.mod_eq_of_lt hr

section Tokens
variable (c : LinearCircuit) (pub w : TableAssignment)

def initToks : List (Fact × Nat) :=
  (usedRows pub "init" "iv" c.logIo).map fun r => (factAt pub "init" "irel" iaCol c.prog.width r, 0)

def finalToks : List (Fact × Nat) :=
  (usedRows pub "final" "fv" c.logIo).map fun r =>
    (factAt pub "final" "frel" faCol c.prog.width r, (w "final" "q" r).val)

def prodToks (k : Nat) : List (Fact × Nat) :=
  ((List.range (1 <<< c.logSteps)).filter fun r => (w "step" (pCol k) r).val = 1).map fun r =>
    (slotFact c w (prCol k) (paCol k) r, r + 1)

def consToks (k : Nat) : List (Fact × Nat) :=
  ((List.range (1 <<< c.logSteps)).filter fun r => (w "step" (cCol k) r).val = 1).map fun r =>
    (slotFact c w (crCol k) (caCol k) r, (w "step" (cqCol k) r).val)

end Tokens

section Decode
variable {c : LinearCircuit} {pub w : TableAssignment}

theorem dec_init : (tupsOf (D c) pub w (initTerm c)).map dec = initToks c pub := by
  have ht : (initTerm c).table = "init" := rfl
  simp only [tupsOf, ht, find_init, List.map_map]
  have env := fun r {s : String} (hm : EmitColumn.pubCol s ∈ (initTable c).columns) =>
    colAt_pub (d := D c) (pub := pub) (w := w) (init_kinded c) hm r
  unfold initToks usedRows
  rw [List.filter_congr fun r _ => by
    show (evalEmitColAt (d := D c) pub w (initTable c) r "iv" == _) = _
    rw [env r (List.mem_append_left _ List.mem_cons_self), beq_one]]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, initTerm, eval_tup]
  rw [dec_tup]
  simp only [factAt, List.map_map]
  refine Prod.ext (Prod.ext ?_ (List.map_congr_left fun j hj => ?_)) rfl
  · show (evalEmitColAt (d := D c) pub w (initTable c) r "irel").val = _
    rw [env r (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))]; rfl
  · show (evalEmitColAt (d := D c) pub w (initTable c) r (iaCol j)).val = _
    rw [env r (List.mem_append_right _ (List.mem_map.2 ⟨j, hj, rfl⟩))]; rfl

theorem dec_final : (tupsOf (D c) pub w (finalTerm c)).map dec = finalToks c pub w := by
  have ht : (finalTerm c).table = "final" := rfl
  simp only [tupsOf, ht, find_final, List.map_map]
  have env := fun r {s : String} (hm : EmitColumn.pubCol s ∈ (finalTable c).columns) =>
    colAt_pub (d := D c) (pub := pub) (w := w) (final_kinded c) hm r
  unfold finalToks usedRows
  rw [List.filter_congr fun r _ => by
    show (evalEmitColAt (d := D c) pub w (finalTable c) r "fv" == _) = _
    rw [env r (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)), beq_one]]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, finalTerm, eval_tup]
  rw [dec_tup]
  simp only [factAt, List.map_map]
  refine Prod.ext (Prod.ext ?_ (List.map_congr_left fun j hj => ?_)) ?_
  · show (evalEmitColAt (d := D c) pub w (finalTable c) r "frel").val = _
    rw [env r (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))]; rfl
  · show (evalEmitColAt (d := D c) pub w (finalTable c) r (faCol j)).val = _
    rw [env r (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, hj, rfl⟩)))]; rfl
  · show (evalEmitColAt (d := D c) pub w (finalTable c) r "q").val = _
    rw [colAt_committed (final_kinded c) (List.mem_append_right _ List.mem_cons_self)]; rfl

theorem dec_prod (hwf : c.wf = true) {k : Nat} (hk : k < c.prodSlots) :
    (tupsOf (D c) pub w (prodTerm c k)).map dec = prodToks c w k := by
  have ht : (prodTerm c k).table = "step" := rfl
  simp only [tupsOf, ht, find_step, List.map_map]
  unfold prodToks
  rw [List.filter_congr fun r _ => by
    show (envS (c := c) pub w r (pCol k) == _) = _
    rw [envS_w pub w (mem_p hk (List.mem_append_left _ List.mem_cons_self)), beq_one]]
  refine List.map_congr_left fun r hr => ?_
  have hr' : r < 1 <<< c.logSteps := List.mem_range.1 (List.mem_filter.1 hr).1
  have hlt : r + 1 < p61 := by
    have := pow_le (wf_logs hwf).1; unfold p61; omega
  simp only [Function.comp, prodTerm, eval_tup]
  rw [dec_tup]
  simp only [slotFact, List.map_map]
  refine Prod.ext (Prod.ext ?_ (List.map_congr_left fun j hj => ?_)) ?_
  · show (envS (c := c) pub w r (prCol k)).val = _
    rw [envS_w pub w (mem_p hk (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))]
  · show (envS (c := c) pub w r (paCol k j)).val = _
    rw [envS_w pub w (mem_p hk (List.mem_append_right _ (mem_cols (List.mem_range.1 hj))))]
  · show (CommRingOps.add (envS (c := c) pub w r "t") (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero)).val = _
    rw [envS_t]
    exact (val_add_one r hlt).2

theorem dec_cons {k : Nat} (hk : k < c.consSlots) :
    (tupsOf (D c) pub w (consTerm c k)).map dec = consToks c w k := by
  have ht : (consTerm c k).table = "step" := rfl
  simp only [tupsOf, ht, find_step, List.map_map]
  unfold consToks
  rw [List.filter_congr fun r _ => by
    show (envS (c := c) pub w r (cCol k) == _) = _
    rw [envS_w pub w (mem_c hk (List.mem_append_left _ List.mem_cons_self)), beq_one]]
  refine List.map_congr_left fun r hr => ?_
  simp only [Function.comp, consTerm, eval_tup]
  rw [dec_tup]
  simp only [slotFact, List.map_map]
  refine Prod.ext (Prod.ext ?_ (List.map_congr_left fun j hj => ?_)) ?_
  · show (envS (c := c) pub w r (crCol k)).val = _
    rw [envS_w pub w (mem_c hk (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))]
  · show (envS (c := c) pub w r (caCol k j)).val = _
    rw [envS_w pub w (mem_c hk (List.mem_append_right _ (mem_cols (List.mem_range.1 hj))))]
  · show (envS (c := c) pub w r (cqCol k)).val = _
    rw [envS_w pub w (mem_c hk (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))]

end Decode

/-! ## The balance the bus enforces -/

section Balance
variable {c : LinearCircuit} {pub w : TableAssignment}

theorem pop_beq_push : ("pop" == "push") = false := by decide
theorem push_beq_pop : ("push" == "pop") = false := by decide

theorem bus_perm (h : Sat (D c) pub w) (hwf : c.wf = true) :
    (initToks c pub ++ (List.range c.prodSlots).flatMap (prodToks c w)).Perm
      ((List.range c.consSlots).flatMap (consToks c w) ++ finalToks c pub w) := by
  obtain ⟨pushes, pops, hpush, hpop, -, hperm⟩ :=
    linmemBusSat_sound_counts (h.2.2.1 (linBus c) (List.mem_singleton_self _))
  have ep := collect_eq "push" _ _ hpush
  have eq := collect_eq "pop" _ _ hpop
  simp only [linBus, List.flatMap_append, List.flatMap_map, List.flatMap_singleton] at ep eq
  simp only [initTerm, prodTerm, consTerm, finalTerm, beq_self_eq_true, pop_beq_push, push_beq_pop,
    ↓reduceIte, Bool.false_eq_true, flatMap_empty, List.append_nil, List.nil_append] at ep eq
  have hm := hperm.map dec
  rw [ep, eq] at hm
  simp only [List.map_append, List.map_flatMap] at hm
  have e1 : (tupsOf (D c) pub w (initTerm c)).map dec = initToks c pub := dec_init
  have e2 : (tupsOf (D c) pub w (finalTerm c)).map dec = finalToks c pub w := dec_final
  simp only [initTerm, finalTerm] at e1 e2
  have e3 : ((List.range c.prodSlots).flatMap fun k => (tupsOf (D c) pub w (prodTerm c k)).map dec) =
      (List.range c.prodSlots).flatMap (prodToks c w) :=
    flatMap_congr_mem fun k hk => dec_prod hwf (List.mem_range.1 hk)
  have e4 : ((List.range c.consSlots).flatMap fun k => (tupsOf (D c) pub w (consTerm c k)).map dec) =
      (List.range c.consSlots).flatMap (consToks c w) :=
    flatMap_congr_mem fun k hk => dec_cons (List.mem_range.1 hk)
  simp only [prodTerm, consTerm] at e3 e4
  rw [e1, e2, e3, e4] at hm
  exact hm

/-- The rows as steps of a run, births kept. -/
def rowSteps (c : LinearCircuit) (w : TableAssignment) : List (List (Fact × Nat) × List Fact) :=
  (List.range (1 <<< c.logSteps)).map fun r => (consTok c w r, prodFacts c w r)

theorem pushesFrom_range' {α : Type} (g : Nat → List (α × Nat) × List α) : ∀ n k,
    pushesFrom k ((List.range' k n).map g) = (List.range' k n).flatMap fun r => (g r).2.map fun a => (a, r + 1)
  | 0, _ => rfl
  | n + 1, k => by
    rw [List.range'_succ, List.map_cons, List.flatMap_cons, ← pushesFrom_range' g n (k + 1)]
    rfl

theorem popsOf_map {α β : Type} (g : β → List (α × Nat) × List α) : ∀ l : List β,
    popsOf (l.map g) = l.flatMap fun r => (g r).1
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.flatMap_cons, ← popsOf_map g l]; rfl

theorem birthsOk_range' {α : Type} (g : Nat → List (α × Nat) × List α) : ∀ n k,
    (∀ r, k ≤ r → r < k + n → ∀ x ∈ (g r).1, x.2 ≤ r) → BirthsOk k ((List.range' k n).map g)
  | 0, _, _ => trivial
  | n + 1, k, h => by
    rw [List.range'_succ, List.map_cons]
    exact ⟨h k (Nat.le_refl _) (by omega), birthsOk_range' g n (k + 1) fun r h1 h2 => h r (by omega) (by omega)⟩

theorem prod_regroup :
    ((List.range c.prodSlots).flatMap (prodToks c w)).Perm (pushesFrom 0 (rowSteps c w)) := by
  unfold rowSteps
  rw [show List.range (1 <<< c.logSteps) = List.range' 0 (1 <<< c.logSteps) from List.range_eq_range',
    pushesFrom_range', ← List.range_eq_range']
  let F : Nat → Nat → List (Fact × Nat) := fun k r =>
    if (w "step" (pCol k) r).val = 1 then [(slotFact c w (prCol k) (paCol k) r, r + 1)] else []
  have hl : (List.range c.prodSlots).flatMap (prodToks c w) =
      (List.range c.prodSlots).flatMap fun k => (List.range (1 <<< c.logSteps)).flatMap fun r => F k r := by
    refine flatMap_congr_mem fun k _ => ?_
    unfold prodToks
    rw [filter_map_filterMap, filterMap_flatMap]
    refine flatMap_congr_mem fun r _ => ?_
    simp only [F]; split <;> simp_all
  have hr : ((List.range (1 <<< c.logSteps)).flatMap fun r => (prodFacts c w r).map fun a => (a, r + 1)) =
      (List.range (1 <<< c.logSteps)).flatMap fun r => (List.range c.prodSlots).flatMap fun k => F k r := by
    refine flatMap_congr_mem fun r _ => ?_
    unfold prodFacts
    rw [List.map_filterMap, filterMap_flatMap]
    refine flatMap_congr_mem fun k _ => ?_
    simp only [F]; split <;> simp_all
  rw [hl, hr]
  exact flatMap_swap F _ _

theorem cons_regroup :
    ((List.range c.consSlots).flatMap (consToks c w)).Perm (popsOf (rowSteps c w)) := by
  unfold rowSteps
  rw [popsOf_map]
  let F : Nat → Nat → List (Fact × Nat) := fun k r =>
    if (w "step" (cCol k) r).val = 1 then [(slotFact c w (crCol k) (caCol k) r, (w "step" (cqCol k) r).val)] else []
  have hl : (List.range c.consSlots).flatMap (consToks c w) =
      (List.range c.consSlots).flatMap fun k => (List.range (1 <<< c.logSteps)).flatMap fun r => F k r := by
    refine flatMap_congr_mem fun k _ => ?_
    unfold consToks
    rw [filter_map_filterMap, filterMap_flatMap]
    refine flatMap_congr_mem fun r _ => ?_
    simp only [F]; split <;> simp_all
  have hr : ((List.range (1 <<< c.logSteps)).flatMap fun r => consTok c w r) =
      (List.range (1 <<< c.logSteps)).flatMap fun r => (List.range c.consSlots).flatMap fun k => F k r := by
    refine flatMap_congr_mem fun r _ => ?_
    unfold consTok
    rw [filterMap_flatMap]
    refine flatMap_congr_mem fun k _ => ?_
    simp only [F]; split <;> simp_all
  rw [hl, hr]
  exact flatMap_swap F _ _

theorem row_balance (h : Sat (D c) pub w) (hwf : c.wf = true) :
    (initToks c pub ++ pushesFrom 0 (rowSteps c w)).Perm (popsOf (rowSteps c w) ++ finalToks c pub w) :=
  ((prod_regroup (c := c) (w := w)).symm.append_left _).trans
    ((bus_perm h hwf).trans ((cons_regroup (c := c) (w := w)).append_right _))

end Balance

/-! ## Births -/

/-- `a - b - 1 = g` with `a, b, g` small naturals gives `b < a`. -/
theorem lt_of_gap {a b : Fp61} {g : Nat} (ha : a.val ≤ 2 ^ 24) (hb : b.val ≤ 2 ^ 24) (hg : g < 2 ^ 24)
    (h : CommRingOps.sub (CommRingOps.sub a b) (Fp61.ofNat 1) = Fp61.ofNat g) : b.val < a.val := by
  have hv := congrArg Fp61.val h
  change (Fp61.sub (Fp61.sub a b) (Fp61.ofNat 1)).val = _ at hv
  rw [Fp61.sub_val, Fp61.sub_val] at hv
  have h1 : (Fp61.ofNat 1).val = 1 := rfl
  rw [h1, val_ofNat (by unfold p61; omega)] at hv
  unfold p61 at hv
  omega

section Births
variable {c : LinearCircuit} {pub w : TableAssignment}

theorem rng_v (j : Nat) : evalEmitColAt (d := D c) pub w (rngTable c) j "v" = Fp61.ofNat j := by
  refine colAt (col := .preprocessedIndex "v") rfl (fun x hx hn => ?_) List.mem_cons_self j
  obtain ⟨a, ha, hka⟩ := rng_kinded c x hx
  rw [hn] at ha
  have hav : a = 'v' := Option.some.inj ha.symm
  subst hav
  cases x with
  | committed n => exact absurd hka.2 (by decide)
  | pubCol n => exact absurd hka.2 (by decide)
  | preprocessedIndex n => exact congrArg _ hn
  | preprocessedValues _ _ => exact hka.elim

/-- Every token the bus carries is born at a time at most `2^logSteps`. -/
theorem pushed_birth_le {x : Fact × Nat} (hx : x ∈ initToks c pub ++ pushesFrom 0 (rowSteps c w)) :
    x.2 ≤ 1 <<< c.logSteps := by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact Nat.zero_le _
  · unfold rowSteps at hx
    rw [show List.range (1 <<< c.logSteps) = List.range' 0 (1 <<< c.logSteps) from List.range_eq_range',
      pushesFrom_range'] at hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range'.1 hr
    show r + 1 ≤ _
    omega

theorem births_ok (h : Sat (D c) pub w) (hwf : c.wf = true) : BirthsOk 0 (rowSteps c w) := by
  unfold rowSteps
  rw [show List.range (1 <<< c.logSteps) = List.range' 0 (1 <<< c.logSteps) from List.range_eq_range']
  refine birthsOk_range' _ _ _ fun r _ hr x hx => ?_
  simp only [Nat.zero_add] at hr
  have hlogs := wf_logs hwf
  -- the token was pushed, so its birth is small
  have hpop : x ∈ popsOf (rowSteps c w) ++ finalToks c pub w := by
    refine List.mem_append_left _ ?_
    unfold rowSteps
    rw [popsOf_map]
    exact List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, hx⟩
  have hsmall := pushed_birth_le ((row_balance h hwf).mem_iff.2 hpop)
  -- the slot it came from
  obtain ⟨k, hk, hx⟩ := List.mem_filterMap.1 hx
  have hk := List.mem_range.1 hk
  split at hx
  · rename_i hflag
    cases hx
    obtain ⟨gap, hgap, he⟩ := beforeBoundSat_sound_row (bb := bornBound k) (find_step c) (find_rng c)
      (fun j _ => rng_v j) (pow_lt_p61 hlogs.1)
      (h.2.2.2 _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)) r hr (by
        show envS (c := c) pub w r (cCol k) = _
        rw [envS_w pub w (mem_c hk (List.mem_append_left _ List.mem_cons_self))]
        exact val_eq_one.1 hflag)
    change CommRingOps.sub (CommRingOps.sub (CommRingOps.add (envS (c := c) pub w r "t")
      (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero)) (envS (c := c) pub w r (cqCol k))) (Fp61.ofNat 1) = _ at he
    rw [envS_t, envS_w pub w (mem_c hk (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))] at he
    have hpow := pow_le hlogs.1
    have hlt : r + 1 < p61 := by unfold p61; omega
    have ha := (val_add_one r hlt).2
    have := lt_of_gap (by rw [ha]; omega) (by simp only at hsmall; omega)
      (Nat.lt_of_lt_of_le hgap (pow_le hlogs.2.2.2)) he
    rw [ha] at this
    show (w "step" (cqCol k) r).val ≤ r
    omega
  · cases hx

end Births

/-! ## Persistent premises -/

theorem pers_in_edb {c : LinearCircuit} {pub w : TableAssignment} (h : Sat (D c) pub w) (hwf : c.wf = true)
    {r k : Nat} (hr : r < 1 <<< c.logSteps) (hk : k < c.persSlots) (hflag : (w "step" (eCol k) r).val = 1) :
    slotFact c w (erCol k) (eaCol k) r ∈ edbFacts c pub := by
  obtain ⟨j, hj, htup, -⟩ := logupPullSat_sound_row (p := persPull c k) (find_step c) (find_edb c)
    (pow_lt_p61 (wf_logs hwf).1) (h.2.1 _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)) r hr (by
      show envS (c := c) pub w r (eCol k) = _
      rw [envS_w pub w (mem_e hk (List.mem_append_left _ List.mem_cons_self))]
      exact val_eq_one.1 hflag)
  have envE := fun {s : String} (hm : EmitColumn.pubCol s ∈ (edbTable c).columns) =>
    colAt_pub (d := D c) (pub := pub) (w := w) (edb_kinded c) hm j
  simp only [evalEmitTuple, persPull, tup, List.map_cons, List.map_map, List.append_nil] at htup
  obtain ⟨hdv, htup⟩ := List.cons.inj htup
  obtain ⟨hrel, hargs⟩ := List.cons.inj htup
  change evalEmitColAt (d := D c) pub w (edbTable c) j "dv" = Fp61.ofNat 1 at hdv
  change evalEmitColAt (d := D c) pub w (edbTable c) j "drel" = envS (c := c) pub w r (erCol k) at hrel
  rw [envE (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))] at hdv
  rw [envE (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))),
    envS_w pub w (mem_e hk (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))] at hrel
  refine List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, by
    show decide ((pub "edb" "dv" j).val = 1) = true
    rw [show pub "edb" "dv" j = Fp61.ofNat 1 from hdv]; rfl⟩, ?_⟩
  unfold factAt slotFact
  refine Prod.ext (by show (pub "edb" "drel" j).val = _; rw [show pub "edb" "drel" j = _ from hrel]) ?_
  refine List.map_congr_left fun jj hjj => ?_
  have hjj' := List.mem_range.1 hjj
  have hx := congrArg (fun l => l[jj]?) hargs
  simp only [List.getElem?_map, List.getElem?_range hjj', Option.map_some, Function.comp,
    Option.some.injEq] at hx
  change evalEmitColAt (d := D c) pub w (edbTable c) j (daCol jj) = envS (c := c) pub w r (eaCol k jj) at hx
  rw [envE (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨jj, hjj, rfl⟩))),
    envS_w pub w (mem_e hk (List.mem_append_right _ (mem_cols hjj')))] at hx
  show (pub "edb" (daCol jj) j).val = _
  rw [show pub "edb" (daCol jj) j = _ from hx]

/-! ## The theorem -/

theorem LRun.drop_idle {α : Type} :
    ∀ {M M' : List α} (os : List (Option (List α × List α))),
      LRun M (os.map fun o => o.getD ([], [])) M' → LRun M (os.filterMap id) M'
  | _, _, [], h => h
  | _, _, none :: os, .fire (R := R) h hr => (LRun.drop_idle os hr).perm_left (by simpa using h)
  | _, _, some e :: os, .fire h hr => .fire h (LRun.drop_idle os hr)

theorem firingEvent_get {c : LinearCircuit} {w : TableAssignment} {i r : Nat} (hi : i < c.prog.rules.length) :
    firingEvent c w (i, r) = (c.prog.rules.get ⟨i, hi⟩).event c.prog.width (envOf w r) := by
  unfold firingEvent
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- **Soundness of the `linear` descriptor.** A satisfying assignment names a run: every firing
`firings c w` extracts is a ground instance of its rule whose persistent premises are rows of the
public EDB, and the firings, in row order, take the public initial multiset to exactly the public
final multiset. -/
theorem linearDescriptor_sound (c : LinearCircuit) (hwf : c.wf = true) {pub w : TableAssignment}
    (h : Sat (compileLinearDescriptor c) pub w) :
    (∀ f ∈ firings c w, f.1 < c.prog.rules.length ∧ Fires c.prog (edbFacts c pub) (firingEvent c w f)) ∧
      LRun (initFacts c pub) ((firings c w).map (firingEvent c w)) (finalFacts c pub) := by
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨r, hr, hf⟩ := List.mem_filterMap.1 hf
    have hr := List.mem_range.1 hr
    cases ha : activeRule c w r with
    | none => rw [ha] at hf; cases hf
    | some i =>
      rw [ha] at hf
      cases hf
      obtain ⟨hi, -, -, hpers⟩ := row_active h hwf hr ha
      refine ⟨hi, c.prog.rules.get ⟨i, hi⟩, List.get_mem _ _, envOf w r, fun a ha' => ?_, (firingEvent_get hi).symm⟩
      have hin : a.ground c.prog.width (envOf w r) ∈ persRow c w r := by
        rw [hpers]; exact List.mem_map.2 ⟨a, ha', rfl⟩
      obtain ⟨k, hk, hx⟩ := List.mem_filterMap.1 hin
      split at hx
      · rename_i hflag
        rw [← Option.some.inj hx]
        exact pers_in_edb h hwf hr (List.mem_range.1 hk) hflag
      · cases hx
  · have hrun := lrun_of_balanced (rowSteps c w) 0 (initToks c pub) (finalToks c pub w)
      (fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact Nat.le_refl _)
      (births_ok h hwf) (row_balance h hwf)
    have hi : (initToks c pub).map Prod.fst = initFacts c pub := by
      simp [initToks, initFacts, List.map_map, Function.comp_def]
    have hf : (finalToks c pub w).map Prod.fst = finalFacts c pub := by
      simp [finalToks, finalFacts, List.map_map, Function.comp_def]
    have hs : strip (rowSteps c w) = ((List.range (1 <<< c.logSteps)).map fun r =>
        (activeRule c w r).map fun i => firingEvent c w (i, r)).map fun o => o.getD ([], []) := by
      unfold strip rowSteps
      simp only [List.map_map]
      refine List.map_congr_left fun r hr => ?_
      have hr := List.mem_range.1 hr
      simp only [Function.comp]
      cases ha : activeRule c w r with
      | none =>
        obtain ⟨h1, h2⟩ := row_idle h hr ha
        simp [h1, h2]
      | some i =>
        obtain ⟨hi, h1, h2, -⟩ := row_active h hwf hr ha
        simp only [Option.map_some, Option.getD_some]
        rw [firingEvent_get hi, h1, h2]
        rfl
    rw [hi, hf, hs] at hrun
    have := LRun.drop_idle _ hrun
    rw [List.filterMap_map] at this
    unfold firings
    rw [List.map_filterMap]
    have e : (List.range (1 <<< c.logSteps)).filterMap
          (id ∘ fun r => (activeRule c w r).map fun i => firingEvent c w (i, r)) =
        (List.range (1 <<< c.logSteps)).filterMap
          (fun r => ((activeRule c w r).map fun i => (i, r)).map (firingEvent c w)) := by
      congr 1; funext r; simp only [Function.comp, id]; cases activeRule c w r <;> rfl
    rw [e] at this
    exact this

/-- The run as `Reaches`. -/
theorem linearDescriptor_reaches (c : LinearCircuit) (hwf : c.wf = true) {pub w : TableAssignment}
    (h : Sat (compileLinearDescriptor c) pub w) :
    Reaches c.prog (edbFacts c pub) (initFacts c pub) (finalFacts c pub) := by
  obtain ⟨hf, hr⟩ := linearDescriptor_sound c hwf h
  refine ⟨_, fun e he => ?_, hr⟩
  obtain ⟨f, hf', rfl⟩ := List.mem_map.1 he
  exact (hf f hf').2

end Dsig.Horn.Linear
