import PanZk.Pancake.CompileProof

/-! # A static shape check for call-free panLang

The translation to crepLang is a forward simulation: `pc_compile_correct` relates a panLang run
that does not fail to the crepLang run of its translation, and says nothing about a panLang run
that fails. Some failures the translation hides: an assignment to an undeclared variable
compiles to `Skip` (`Tooth.error_not_preserved`), a field of a non-structure to the constant `0`,
the address of a load of no words is never evaluated, and so on.

`safeProg Γ p` is a decidable check, for the statements that a compiled entry body may contain
(no calls, exceptions, external calls, 32-bit or byte memory operations, globals or shared
memory), that rules out every failure the translation hides. `Γ` gives the shape of each local in
scope. It checks:

* every variable read or assigned is in scope, and an assignment keeps its shape;
* a field is read at an index of a structure, the address of a load, store or condition is one
  word, operator arguments are words, subtraction and multiplication take two of them, and a
  shift is by less than 64;
* a returned value has at most 32 words;
* a value of no words (whose translation is no expression at all) is computed without reading
  memory (`memFree`), and so is the structure a field is read from, whose other fields the
  translation drops.

What it leaves to the run is memory: a load or store outside `memaddrs`. The translation reads and
writes exactly the same words, so such a failure is reflected in crepLang (`SafeProg.lean`).

This file proves the facts about panLang alone: the check gives typed values (`eval_shape`),
expressions that read no memory evaluate (`eval_memFree`), a checked program never meets the
unmodelled shared memory (`safe_total`), and normal completion keeps the locals typed
(`typed_preserved`). -/

namespace PanZk.Pancake.Compile

set_option autoImplicit false

/-- The shapes of the locals in scope. -/
abbrev ShapeEnv := List (Name × Pan.Shape)

mutual
/-- panLang evaluates the expression without reading memory. -/
def memFree : Pan.Exp → Bool
  | .Const _ | .Var _ _ | .BaseAddr | .TopAddr | .BytesInWord => true
  | .Struct es | .Op _ es | .PanopMul es => memFrees es
  | .Field _ e | .Shift _ e _ => memFree e
  | .Load sh a => Pan.sizeOfShape sh == 0 && memFree a
  | .Load32 _ | .LoadByte _ => false
  | .Cmp _ l r => memFree l && memFree r

def memFrees : List Pan.Exp → Bool
  | [] => true
  | e :: es => memFree e && memFrees es
end

def isOne : Option Pan.Shape → Bool
  | some .One => true
  | _ => false

/-- The number of operands an operator is defined on: two for subtraction, any for the rest. -/
def opArity : Binop → Nat → Bool
  | .Sub, n => n == 2
  | _, _ => true

mutual
/-- The shape of an expression whose evaluation cannot fail except at a memory access, or
`none`. -/
def typeExp (Γ : ShapeEnv) : Pan.Exp → Option Pan.Shape
  | .Const _ | .BaseAddr | .TopAddr | .BytesInWord => some .One
  | .Var .Local x => lookup x Γ
  | .Var .Global _ => none
  | .Struct es => (typeExps Γ es).map .Comb
  | .Field i e =>
      match typeExp Γ e with
      | some (.Comb shs) => if memFree e then shs[i]? else none
      | _ => none
  | .Load sh a =>
      if isOne (typeExp Γ a) && (Pan.sizeOfShape sh != 0 || memFree a) then some sh else none
  | .Load32 _ | .LoadByte _ => none
  | .Op op es => if typeOnes Γ es && opArity op es.length then some .One else none
  | .PanopMul es => if typeOnes Γ es && es.length == 2 then some .One else none
  | .Cmp _ l r => if isOne (typeExp Γ l) && isOne (typeExp Γ r) then some .One else none
  | .Shift _ e n => if isOne (typeExp Γ e) && decide (n < 64) then some .One else none

def typeExps (Γ : ShapeEnv) : List Pan.Exp → Option (List Pan.Shape)
  | [] => some []
  | e :: es =>
      match typeExp Γ e, typeExps Γ es with
      | some sh, some shs => some (sh :: shs)
      | _, _ => none

def typeOnes (Γ : ShapeEnv) : List Pan.Exp → Bool
  | [] => true
  | e :: es => isOne (typeExp Γ e) && typeOnes Γ es
end

/-- The static check of a call-free statement in the scope `Γ`. -/
def safeProg (Γ : ShapeEnv) : Pan.Prog → Bool
  | .Skip | .Annot _ _ | .Break | .Continue | .Tick => true
  | .Dec v _ e body =>
      match typeExp Γ e with
      | some sh => safeProg (insert v sh Γ) body
      | none => false
  | .Assign .Local x e =>
      match typeExp Γ e, lookup x Γ with
      | some sh, some sh' => Pan.shapeEq sh sh'
      | _, _ => false
  | .Store d e => isOne (typeExp Γ d) && (typeExp Γ e).isSome
  | .Seq a b => safeProg Γ a && safeProg Γ b
  | .If c a b => isOne (typeExp Γ c) && safeProg Γ a && safeProg Γ b
  | .While c b => isOne (typeExp Γ c) && safeProg Γ b
  | .Return e =>
      match typeExp Γ e with
      | some sh => decide (Pan.sizeOfShape sh ≤ 32)
      | none => false
  | _ => false

/-- Every local in scope is bound, with its static shape. -/
def TypedLocals (Γ : ShapeEnv) (l : List (Name × Pan.Value)) : Prop :=
  ∀ x sh, lookup x Γ = some sh → ∃ v, lookup x l = some v ∧ Pan.shapeOf v = sh

/-! ## Small facts -/

theorem isOne_iff (o : Option Pan.Shape) : isOne o = true ↔ o = some .One := by
  constructor
  · intro h
    match o, h with
    | some .One, _ => rfl
  · rintro rfl; rfl

mutual
theorem shapeEq_refl : (a : Pan.Shape) → Pan.shapeEq a a = true
  | .One => by rw [Pan.shapeEq]
  | .Comb xs => by rw [Pan.shapeEq]; exact shapesEq_refl xs

theorem shapesEq_refl : (xs : List Pan.Shape) → Pan.shapesEq xs xs = true
  | [] => by rw [Pan.shapesEq]
  | x :: xs => by rw [Pan.shapesEq, shapeEq_refl x, shapesEq_refl xs]; rfl
end

theorem typedLocals_insert {Γ : ShapeEnv} {l : List (Name × Pan.Value)} (h : TypedLocals Γ l)
    (v : Name) (value : Pan.Value) :
    TypedLocals (insert v (Pan.shapeOf value) Γ) (insert v value l) := by
  intro x sh hx
  by_cases hxv : x = v
  · subst hxv
    rw [lookup_insert_self] at hx
    cases hx
    exact ⟨value, lookup_insert_self _ _ _, rfl⟩
  · rw [lookup_insert_ne hxv] at hx
    rw [lookup_insert_ne hxv]
    exact h x sh hx

theorem typedLocals_congr {Γ : ShapeEnv} {l l' : List (Name × Pan.Value)} (h : TypedLocals Γ l)
    (heq : ∀ x, (lookup x Γ).isSome → lookup x l' = lookup x l) : TypedLocals Γ l' := by
  intro x sh hx
  rw [heq x (by rw [hx]; rfl)]
  exact h x sh hx

theorem sizeOfShape_comb_eq_zero {shs : List Pan.Shape} (h : Pan.sizeOfShape (.Comb shs) = 0) :
    ∀ sh ∈ shs, Pan.sizeOfShape sh = 0 := by
  induction shs with
  | nil => intro sh hsh; cases hsh
  | cons x xs ih =>
    rw [Pan.sizeOfShape_comb_cons] at h
    intro sh hsh
    cases hsh with
    | head => omega
    | tail _ h' => exact ih (by omega) sh h'

theorem getElem?_mem {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : a ∈ l := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, rfl⟩ := h
  exact List.getElem_mem hi

/-! ## Expressions -/

mutual
/-- A checked expression of no words reads no memory. -/
theorem typeExp_zero_memFree (Γ : ShapeEnv) :
    (e : Pan.Exp) → (sh : Pan.Shape) → typeExp Γ e = some sh → Pan.sizeOfShape sh = 0 →
    memFree e = true
  | .Const _, sh, h, hz | .BaseAddr, sh, h, hz | .TopAddr, sh, h, hz
  | .BytesInWord, sh, h, hz => by rw [memFree]
  | .Var _ _, _, _, _ => by rw [memFree]
  | .Struct es, sh, h, hz => by
    rw [typeExp] at h
    cases hes : typeExps Γ es with
    | none => rw [hes] at h; cases h
    | some shs =>
      rw [hes] at h
      cases h
      rw [memFree]
      exact typeExps_zero_memFrees Γ es shs hes (sizeOfShape_comb_eq_zero hz)
  | .Field i e, sh, h, _ => by
    rw [typeExp] at h
    rw [memFree]
    split at h
    · by_cases hm : memFree e = true
      · exact hm
      · simp [hm] at h
    · cases h
  | .Load sh' a, sh, h, hz => by
    rw [typeExp] at h
    rw [memFree]
    by_cases hc : (isOne (typeExp Γ a) && (Pan.sizeOfShape sh' != 0 || memFree a)) = true
    · simp only [hc, ite_true] at h
      cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hz, hc.2.resolve_left (by omega)⟩
    · simp only [hc, Bool.false_eq_true, ite_false] at h; cases h
  | .Load32 _, sh, h, _ | .LoadByte _, sh, h, _ => by rw [typeExp] at h; cases h
  | .Op _ _, sh, h, hz | .PanopMul _, sh, h, hz | .Cmp _ _ _, sh, h, hz
  | .Shift _ _ _, sh, h, hz => by
    rw [typeExp] at h
    split at h
    · cases h; rw [Pan.sizeOfShape_one] at hz; cases hz
    · cases h

theorem typeExps_zero_memFrees (Γ : ShapeEnv) :
    (es : List Pan.Exp) → (shs : List Pan.Shape) → typeExps Γ es = some shs →
    (∀ sh ∈ shs, Pan.sizeOfShape sh = 0) → memFrees es = true
  | [], _, _, _ => by rw [memFrees]
  | e :: es, shs, h, hz => by
    rw [typeExps] at h
    cases he : typeExp Γ e with
    | none => rw [he] at h; cases h
    | some sh =>
      cases hes : typeExps Γ es with
      | none => rw [he, hes] at h; cases h
      | some shs' =>
        rw [he, hes] at h
        cases h
        rw [memFrees, typeExp_zero_memFree Γ e sh he (hz sh (by simp)),
          typeExps_zero_memFrees Γ es shs' hes (fun x hx => hz x (by simp [hx]))]
        rfl
end

theorem typeOnes_iff (Γ : ShapeEnv) :
    (es : List Pan.Exp) → typeOnes Γ es = true ↔ ∀ e ∈ es, typeExp Γ e = some .One
  | [] => by simp [typeOnes]
  | e :: es => by
    rw [typeOnes, Bool.and_eq_true, isOne_iff, typeOnes_iff Γ es]
    simp

theorem shapeOf_eq_one {v : Pan.Value} (h : Pan.shapeOf v = .One) : ∃ w, v = .Val (.Word w) := by
  cases v with
  | Val x => cases x with | Word w => exact ⟨w, rfl⟩
  | Struct vs => rw [Pan.shapeOf_struct] at h; cases h

theorem mapM_asWord_of_one {vs : List Pan.Value} (h : ∀ v ∈ vs, Pan.shapeOf v = .One) :
    ∃ ws, vs.mapM Pan.asWord = some ws ∧ ws.length = vs.length := by
  induction vs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons v vs ih =>
    obtain ⟨w, rfl⟩ := shapeOf_eq_one (h v (by simp))
    obtain ⟨ws, hws, hlen⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨w :: ws, ?_, by simp [hlen]⟩
    rw [List.mapM_cons, hws]
    rfl

theorem evalList_length {s : PanState} :
    (es : List Pan.Exp) → (vs : List Pan.Value) → Pan.evalList s es = some vs →
    vs.length = es.length
  | [], vs, h => by rw [Pan.evalList] at h; cases h; rfl
  | e :: es, vs, h => by
    obtain ⟨v, vs', _, hvs, rfl⟩ := evalList_cons_eq_some h
    simp [evalList_length es vs' hvs]

mutual
/-- A checked expression evaluates to a value of its static shape. -/
theorem eval_shape {Γ : ShapeEnv} {s : PanState} (hΓ : TypedLocals Γ s.locals) :
    (e : Pan.Exp) → (sh : Pan.Shape) → (v : Pan.Value) → typeExp Γ e = some sh →
    Pan.eval s e = some v → Pan.shapeOf v = sh
  | .Const _, sh, v, ht, h | .BaseAddr, sh, v, ht, h | .TopAddr, sh, v, ht, h
  | .BytesInWord, sh, v, ht, h => by
    rw [typeExp] at ht; rw [Pan.eval] at h; cases ht; cases h
    exact Pan.shapeOf_val _
  | .Var .Local x, sh, v, ht, h => by
    rw [typeExp] at ht; rw [Pan.eval] at h
    obtain ⟨v', hv', hsh⟩ := hΓ x sh ht
    simp only [Pan.lookupKVar] at h
    rw [hv'] at h; cases h; exact hsh
  | .Var .Global _, sh, v, ht, _ => by rw [typeExp] at ht; cases ht
  | .Struct es, sh, v, ht, h => by
    rw [typeExp] at ht; rw [Pan.eval] at h
    cases hes : typeExps Γ es with
    | none => rw [hes] at ht; cases ht
    | some shs =>
      rw [hes] at ht; cases ht
      cases hvs : Pan.evalList s es with
      | none => rw [hvs] at h; simp at h
      | some vs =>
        rw [hvs] at h; simp at h; subst h
        rw [Pan.shapeOf_struct, evals_shape hΓ es shs vs hes hvs]
  | .Field i e, sh, v, ht, h => by
    rw [typeExp] at ht; rw [Pan.eval] at h
    cases hte : typeExp Γ e with
    | none => rw [hte] at ht; cases ht
    | some she =>
      rw [hte] at ht
      cases she with
      | One => cases ht
      | Comb shs =>
        simp only at ht
        by_cases hm : memFree e = true
        · simp only [hm, ite_true] at ht
          cases hv : Pan.eval s e with
          | none => rw [hv] at h; simp at h
          | some ev =>
            rw [hv] at h
            have hsh := eval_shape hΓ e _ ev hte hv
            cases ev with
            | Val _ => rw [Pan.shapeOf_val] at hsh; cases hsh
            | Struct vs =>
              simp only [Option.bind_eq_bind, Option.bind_some] at h
              rw [Pan.shapeOf_struct] at hsh
              cases hsh
              rw [List.getElem?_map, h] at ht
              cases ht
              rfl
        · simp only [hm, Bool.false_eq_true, ite_false] at ht; cases ht
  | .Load sh' a, sh, v, ht, h => by
    rw [typeExp] at ht; rw [Pan.eval] at h
    split at ht
    · cases ht
      cases hv : Pan.eval s a with
      | none => rw [hv] at h; simp at h
      | some av =>
        rw [hv] at h
        cases av with
        | Struct _ => simp at h
        | Val wl =>
          cases wl with
          | Word w =>
            simp only [Option.bind_eq_bind, Option.bind_some] at h
            exact (memLoad_flat _ _ _ w v h).1
    · cases ht
  | .Load32 _, sh, v, ht, _ | .LoadByte _, sh, v, ht, _ => by rw [typeExp] at ht; cases ht
  | .Op _ es, sh, v, ht, h | .PanopMul es, sh, v, ht, h => by
    rw [typeExp] at ht; rw [Pan.eval] at h
    split at ht
    · cases ht
      cases hvs : Pan.evalList s es with
      | none => rw [hvs] at h; simp at h
      | some vs =>
        rw [hvs] at h
        simp only [Option.bind_eq_bind, Option.bind_some] at h
        cases hws : vs.mapM Pan.asWord with
        | none => rw [hws] at h; simp at h
        | some ws =>
          rw [hws] at h
          simp only [Option.bind_some] at h
          obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp h
          cases hr; exact Pan.shapeOf_val _
    · cases ht
  | .Cmp _ l r, sh, v, ht, h => by
    rw [typeExp] at ht; rw [Pan.eval] at h
    split at ht
    · cases ht
      cases hl : Pan.eval s l >>= Pan.asWord with
      | none => rw [hl] at h; simp at h
      | some lw =>
        cases hr : Pan.eval s r >>= Pan.asWord with
        | none => rw [hl, hr] at h; simp at h
        | some rw' => rw [hl, hr] at h; simp at h; subst h; exact Pan.shapeOf_val _
    · cases ht
  | .Shift _ e n, sh, v, ht, h => by
    rw [typeExp] at ht; rw [Pan.eval] at h
    split at ht
    · cases ht
      cases he : Pan.eval s e >>= Pan.asWord with
      | none => rw [he] at h; simp at h
      | some w =>
        rw [he] at h
        simp only [Option.bind_eq_bind, Option.bind_some] at h
        obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp h
        cases hr; exact Pan.shapeOf_val _
    · cases ht

theorem evals_shape {Γ : ShapeEnv} {s : PanState} (hΓ : TypedLocals Γ s.locals) :
    (es : List Pan.Exp) → (shs : List Pan.Shape) → (vs : List Pan.Value) →
    typeExps Γ es = some shs → Pan.evalList s es = some vs → vs.map Pan.shapeOf = shs
  | [], shs, vs, ht, h => by
    rw [typeExps] at ht; rw [Pan.evalList] at h; cases ht; cases h; rfl
  | e :: es, shs, vs, ht, h => by
    rw [typeExps] at ht
    obtain ⟨v, vs', hv, hvs, rfl⟩ := evalList_cons_eq_some h
    cases he : typeExp Γ e with
    | none => rw [he] at ht; cases ht
    | some sh =>
      cases hes : typeExps Γ es with
      | none => rw [he, hes] at ht; cases ht
      | some shs' =>
        rw [he, hes] at ht
        cases ht
        rw [List.map_cons, eval_shape hΓ e sh v he hv, evals_shape hΓ es shs' vs' hes hvs]
end

/-- Words evaluated from expressions checked to be words. -/
theorem evalList_ones {Γ : ShapeEnv} {s : PanState} (hΓ : TypedLocals Γ s.locals)
    {es : List Pan.Exp} {vs : List Pan.Value} (ht : typeOnes Γ es = true)
    (h : Pan.evalList s es = some vs) :
    ∃ ws, vs.mapM Pan.asWord = some ws ∧ ws.length = es.length := by
  have hone : ∀ v ∈ vs, Pan.shapeOf v = .One := by
    have key : ∀ (es : List Pan.Exp) (vs : List Pan.Value), typeOnes Γ es = true →
        Pan.evalList s es = some vs → ∀ v ∈ vs, Pan.shapeOf v = .One := by
      intro es
      induction es with
      | nil => intro vs _ h; rw [Pan.evalList] at h; cases h; intro v hv; cases hv
      | cons e es ih =>
        intro vs ht h
        rw [typeOnes, Bool.and_eq_true, isOne_iff] at ht
        obtain ⟨v, vs', hv, hvs, rfl⟩ := evalList_cons_eq_some h
        intro x hx
        cases hx with
        | head => exact eval_shape hΓ e _ v ht.1 hv
        | tail _ hx' => exact ih vs' ht.2 hvs x hx'
    exact key es vs ht h
  obtain ⟨ws, hws, hlen⟩ := mapM_asWord_of_one hone
  exact ⟨ws, hws, by rw [hlen, evalList_length es vs h]⟩

mutual
/-- A load of no words reads no memory. -/
theorem memLoad_zero (ma : List Word) (mem : List (Word × WordLab)) :
    (sh : Pan.Shape) → (a : Word) → Pan.sizeOfShape sh = 0 →
    ∃ v, Pan.memLoad sh a ma mem = some v
  | .One, _, h => by rw [Pan.sizeOfShape_one] at h; cases h
  | .Comb shs, a, h => by
    obtain ⟨vs, hvs⟩ := memLoadList_zero ma mem shs a (sizeOfShape_comb_eq_zero h)
    exact ⟨.Struct vs, by rw [Pan.memLoad, hvs]; rfl⟩

theorem memLoadList_zero (ma : List Word) (mem : List (Word × WordLab)) :
    (shs : List Pan.Shape) → (a : Word) → (∀ sh ∈ shs, Pan.sizeOfShape sh = 0) →
    ∃ vs, Pan.memLoad.memLoadList shs a ma mem = some vs
  | [], _, _ => ⟨[], by rw [Pan.memLoad.memLoadList]⟩
  | sh :: shs, a, h => by
    obtain ⟨v, hv⟩ := memLoad_zero ma mem sh a (h sh (by simp))
    obtain ⟨vs, hvs⟩ := memLoadList_zero ma mem shs (a + 8 * BitVec.ofNat 64 (Pan.sizeOfShape sh))
      (fun x hx => h x (by simp [hx]))
    exact ⟨v :: vs, by rw [Pan.memLoad.memLoadList, hv, hvs]; rfl⟩
end

mutual
/-- A checked expression that reads no memory evaluates. -/
theorem eval_memFree {Γ : ShapeEnv} {s : PanState} (hΓ : TypedLocals Γ s.locals) :
    (e : Pan.Exp) → (sh : Pan.Shape) → typeExp Γ e = some sh → memFree e = true →
    ∃ v, Pan.eval s e = some v
  | .Const _, _, _, _ => ⟨_, by rw [Pan.eval]⟩
  | .BaseAddr, _, _, _ => ⟨_, by rw [Pan.eval]⟩
  | .TopAddr, _, _, _ => ⟨_, by rw [Pan.eval]⟩
  | .BytesInWord, _, _, _ => ⟨_, by rw [Pan.eval]⟩
  | .Var .Local x, sh, ht, _ => by
    rw [typeExp] at ht
    obtain ⟨v, hv, _⟩ := hΓ x sh ht
    exact ⟨v, by rw [Pan.eval]; exact hv⟩
  | .Var .Global _, sh, ht, _ => by rw [typeExp] at ht; cases ht
  | .Struct es, sh, ht, hm => by
    rw [typeExp] at ht
    rw [memFree] at hm
    cases hes : typeExps Γ es with
    | none => rw [hes] at ht; cases ht
    | some shs =>
      obtain ⟨vs, hvs⟩ := evals_memFree hΓ es shs hes hm
      exact ⟨.Struct vs, by rw [Pan.eval, hvs]; rfl⟩
  | .Field i e, sh, ht, hm => by
    rw [typeExp] at ht
    rw [memFree] at hm
    cases hte : typeExp Γ e with
    | none => rw [hte] at ht; cases ht
    | some she =>
      rw [hte] at ht
      cases she with
      | One => cases ht
      | Comb shs =>
        simp only [hm, ite_true] at ht
        obtain ⟨ev, hev⟩ := eval_memFree hΓ e _ hte hm
        have hsh := eval_shape hΓ e _ ev hte hev
        cases ev with
        | Val _ => rw [Pan.shapeOf_val] at hsh; cases hsh
        | Struct vs =>
          rw [Pan.shapeOf_struct] at hsh
          cases hsh
          rw [List.getElem?_map] at ht
          cases hvi : vs[i]? with
          | none => rw [hvi] at ht; cases ht
          | some vi => exact ⟨vi, by rw [Pan.eval, hev]; exact hvi⟩
  | .Load sh' a, sh, ht, hm => by
    rw [typeExp] at ht
    rw [memFree, Bool.and_eq_true, beq_iff_eq] at hm
    split at ht
    · rename_i hc
      rw [Bool.and_eq_true, isOne_iff] at hc
      obtain ⟨av, hav⟩ := eval_memFree hΓ a _ hc.1 hm.2
      obtain ⟨w, rfl⟩ := shapeOf_eq_one (eval_shape hΓ a _ av hc.1 hav)
      obtain ⟨v, hv⟩ := memLoad_zero s.memaddrs s.memory sh' w hm.1
      exact ⟨v, by rw [Pan.eval, hav]; exact hv⟩
    · cases ht
  | .Load32 _, sh, ht, _ | .LoadByte _, sh, ht, _ => by rw [typeExp] at ht; cases ht
  | .Op op es, sh, ht, hm => by
    rw [typeExp] at ht
    rw [memFree] at hm
    split at ht
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      obtain ⟨vs, hvs⟩ := evals_memFree_ones hΓ es hc.1 hm
      obtain ⟨ws, hws, hlen⟩ := evalList_ones hΓ hc.1 hvs
      have hop : ∃ r, wordOp op ws = some r := by
        cases op with
        | Sub =>
          have h2 : es.length = 2 := by simpa [opArity] using hc.2
          rw [h2] at hlen
          match ws, hlen with
          | [x, y], _ => exact ⟨x - y, rfl⟩
        | Add => exact ⟨_, rfl⟩
        | And => exact ⟨_, rfl⟩
        | Or => exact ⟨_, rfl⟩
        | Xor => exact ⟨_, rfl⟩
      obtain ⟨r, hr⟩ := hop
      exact ⟨Pan.valWord r, by rw [Pan.eval, hvs]; simp [hws, hr]⟩
    · cases ht
  | .PanopMul es, sh, ht, hm => by
    rw [typeExp] at ht
    rw [memFree] at hm
    split at ht
    · rename_i hc
      rw [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨vs, hvs⟩ := evals_memFree_ones hΓ es hc.1 hm
      obtain ⟨ws, hws, hlen⟩ := evalList_ones hΓ hc.1 hvs
      rw [hc.2] at hlen
      match ws, hlen, hws with
      | [x, y], _, hws => exact ⟨Pan.valWord (x * y), by rw [Pan.eval, hvs]; simp [hws, wordMul]⟩
    · cases ht
  | .Cmp c l r, sh, ht, hm => by
    rw [typeExp] at ht
    rw [memFree, Bool.and_eq_true] at hm
    split at ht
    · rename_i hc
      rw [Bool.and_eq_true, isOne_iff, isOne_iff] at hc
      obtain ⟨lv, hlv⟩ := eval_memFree hΓ l _ hc.1 hm.1
      obtain ⟨rv, hrv⟩ := eval_memFree hΓ r _ hc.2 hm.2
      obtain ⟨lw, rfl⟩ := shapeOf_eq_one (eval_shape hΓ l _ lv hc.1 hlv)
      obtain ⟨rw', rfl⟩ := shapeOf_eq_one (eval_shape hΓ r _ rv hc.2 hrv)
      exact ⟨_, by rw [Pan.eval, hlv, hrv]; rfl⟩
    · cases ht
  | .Shift sf e n, sh, ht, hm => by
    rw [typeExp] at ht
    rw [memFree] at hm
    split at ht
    · rename_i hc
      rw [Bool.and_eq_true, isOne_iff, decide_eq_true_iff] at hc
      obtain ⟨ev, hev⟩ := eval_memFree hΓ e _ hc.1 hm
      obtain ⟨w, rfl⟩ := shapeOf_eq_one (eval_shape hΓ e _ ev hc.1 hev)
      have hs : ∃ r, wordShift sf w n = some r := by
        unfold wordShift
        split
        · rename_i hb
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hb
          omega
        · exact ⟨_, rfl⟩
      obtain ⟨r, hr⟩ := hs
      exact ⟨Pan.valWord r, by rw [Pan.eval, hev]; simp [Pan.asWord, hr]⟩
    · cases ht

theorem evals_memFree {Γ : ShapeEnv} {s : PanState} (hΓ : TypedLocals Γ s.locals) :
    (es : List Pan.Exp) → (shs : List Pan.Shape) → typeExps Γ es = some shs →
    memFrees es = true → ∃ vs, Pan.evalList s es = some vs
  | [], _, _, _ => ⟨[], by rw [Pan.evalList]⟩
  | e :: es, shs, ht, hm => by
    rw [typeExps] at ht
    rw [memFrees, Bool.and_eq_true] at hm
    cases he : typeExp Γ e with
    | none => rw [he] at ht; cases ht
    | some sh =>
      cases hes : typeExps Γ es with
      | none => rw [he, hes] at ht; cases ht
      | some shs' =>
        obtain ⟨v, hv⟩ := eval_memFree hΓ e sh he hm.1
        obtain ⟨vs, hvs⟩ := evals_memFree hΓ es shs' hes hm.2
        exact ⟨v :: vs, by rw [Pan.evalList, hv, hvs]; rfl⟩

theorem evals_memFree_ones {Γ : ShapeEnv} {s : PanState} (hΓ : TypedLocals Γ s.locals) :
    (es : List Pan.Exp) → typeOnes Γ es = true → memFrees es = true →
    ∃ vs, Pan.evalList s es = some vs
  | [], _, _ => ⟨[], by rw [Pan.evalList]⟩
  | e :: es, ht, hm => by
    rw [typeOnes, Bool.and_eq_true, isOne_iff] at ht
    rw [memFrees, Bool.and_eq_true] at hm
    obtain ⟨v, hv⟩ := eval_memFree hΓ e _ ht.1 hm.1
    obtain ⟨vs, hvs⟩ := evals_memFree_ones hΓ es ht.2 hm.2
    exact ⟨v :: vs, by rw [Pan.evalList, hv, hvs]; rfl⟩
end

/-! ## Statements -/

/-- Induction on a statement and a state: smaller clock, or the same clock and a smaller
statement. -/
theorem prog_clock_induction (P : Pan.Prog → PanState → Prop)
    (step : ∀ p s, (∀ p' s', s'.clock < s.clock → P p' s') →
      (∀ p' s', s'.clock ≤ s.clock → sizeOf p' < sizeOf p → P p' s') → P p s) :
    ∀ p s, P p s := by
  have key : ∀ (c n : Nat) (p : Pan.Prog) (s : PanState), s.clock < c → sizeOf p < n → P p s := by
    intro c
    induction c with
    | zero => intro n p s h; omega
    | succ c ihc =>
      intro n
      induction n with
      | zero => intro p s _ h; omega
      | succ n ihn =>
        intro p s hc hn
        exact step p s (fun p' s' h => ihc (sizeOf p' + 1) p' s' (by omega) (by omega))
          (fun p' s' h1 h2 => ihn p' s' (by omega) (by omega))
  exact fun p s => key (s.clock + 1) (sizeOf p + 1) p s (by omega) (by omega)

mutual
theorem localisedExp_of_typeExp (Γ : ShapeEnv) :
    (e : Pan.Exp) → (sh : Pan.Shape) → typeExp Γ e = some sh → localisedExp e = true
  | .Const _, _, _ | .BaseAddr, _, _ | .TopAddr, _, _ | .BytesInWord, _, _ => by
    rw [localisedExp]
  | .Var .Local _, _, _ => by rw [localisedExp]
  | .Var .Global _, _, h => by rw [typeExp] at h; cases h
  | .Struct es, sh, h => by
    rw [typeExp] at h
    rw [localisedExp]
    cases hes : typeExps Γ es with
    | none => rw [hes] at h; cases h
    | some shs => exact localisedExps_of_typeExps Γ es shs hes
  | .Field i e, sh, h => by
    rw [typeExp] at h
    rw [localisedExp]
    cases he : typeExp Γ e with
    | none => rw [he] at h; cases h
    | some she => exact localisedExp_of_typeExp Γ e she he
  | .Load _ a, sh, h => by
    rw [typeExp] at h
    rw [localisedExp]
    split at h
    · rename_i hc
      rw [Bool.and_eq_true, isOne_iff] at hc
      exact localisedExp_of_typeExp Γ a _ hc.1
    · cases h
  | .Load32 _, _, h | .LoadByte _, _, h => by rw [typeExp] at h; cases h
  | .Op _ es, sh, h | .PanopMul es, sh, h => by
    rw [typeExp] at h
    rw [localisedExp]
    split at h
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      exact localisedExps_of_typeOnes Γ es hc.1
    · cases h
  | .Cmp _ l r, sh, h => by
    rw [typeExp] at h
    rw [localisedExp]
    split at h
    · rename_i hc
      rw [Bool.and_eq_true, isOne_iff, isOne_iff] at hc
      rw [localisedExp_of_typeExp Γ l _ hc.1, localisedExp_of_typeExp Γ r _ hc.2]
      rfl
    · cases h
  | .Shift _ e _, sh, h => by
    rw [typeExp] at h
    rw [localisedExp]
    split at h
    · rename_i hc
      rw [Bool.and_eq_true, isOne_iff] at hc
      exact localisedExp_of_typeExp Γ e _ hc.1
    · cases h

theorem localisedExps_of_typeExps (Γ : ShapeEnv) :
    (es : List Pan.Exp) → (shs : List Pan.Shape) → typeExps Γ es = some shs →
    localisedExps es = true
  | [], _, _ => by rw [localisedExps]
  | e :: es, shs, h => by
    rw [typeExps] at h
    rw [localisedExps]
    cases he : typeExp Γ e with
    | none => rw [he] at h; cases h
    | some sh =>
      cases hes : typeExps Γ es with
      | none => rw [he, hes] at h; cases h
      | some shs' =>
        rw [localisedExp_of_typeExp Γ e sh he, localisedExps_of_typeExps Γ es shs' hes]
        rfl

theorem localisedExps_of_typeOnes (Γ : ShapeEnv) :
    (es : List Pan.Exp) → typeOnes Γ es = true → localisedExps es = true
  | [], _ => by rw [localisedExps]
  | e :: es, h => by
    rw [typeOnes, Bool.and_eq_true, isOne_iff] at h
    rw [localisedExps, localisedExp_of_typeExp Γ e _ h.1, localisedExps_of_typeOnes Γ es h.2]
    rfl
end

theorem localisedProg_of_safe : (p : Pan.Prog) → (Γ : ShapeEnv) → safeProg Γ p = true →
    localisedProg p = true
  | .Skip, _, _ | .Annot _ _, _, _ | .Break, _, _ | .Continue, _, _ | .Tick, _, _ => by
    rw [localisedProg]
  | .Dec v _ e body, Γ, h => by
    rw [safeProg] at h
    rw [localisedProg]
    cases he : typeExp Γ e with
    | none => rw [he] at h; cases h
    | some sh =>
      rw [he] at h
      rw [localisedExp_of_typeExp Γ e sh he, localisedProg_of_safe body _ h]
      rfl
  | .Assign .Local x e, Γ, h => by
    rw [safeProg] at h
    rw [localisedProg]
    cases he : typeExp Γ e with
    | none => rw [he] at h; cases h
    | some sh => exact localisedExp_of_typeExp Γ e sh he
  | .Store d e, Γ, h => by
    rw [safeProg, Bool.and_eq_true, isOne_iff] at h
    rw [localisedProg]
    obtain ⟨she, hse⟩ := Option.isSome_iff_exists.mp h.2
    rw [localisedExp_of_typeExp Γ d _ h.1, localisedExp_of_typeExp Γ e _ hse]
    rfl
  | .Seq a b, Γ, h => by
    rw [safeProg, Bool.and_eq_true] at h
    rw [localisedProg, localisedProg_of_safe a Γ h.1, localisedProg_of_safe b Γ h.2]
    rfl
  | .If c a b, Γ, h => by
    rw [safeProg, Bool.and_eq_true, Bool.and_eq_true, isOne_iff] at h
    rw [localisedProg, localisedExp_of_typeExp Γ c _ h.1.1, localisedProg_of_safe a Γ h.1.2,
      localisedProg_of_safe b Γ h.2]
    rfl
  | .While c b, Γ, h => by
    rw [safeProg, Bool.and_eq_true, isOne_iff] at h
    rw [localisedProg, localisedExp_of_typeExp Γ c _ h.1, localisedProg_of_safe b Γ h.2]
    rfl
  | .Return e, Γ, h => by
    rw [safeProg] at h
    rw [localisedProg]
    cases he : typeExp Γ e with
    | none => rw [he] at h; cases h
    | some sh => exact localisedExp_of_typeExp Γ e sh he
  | .Assign .Global _ _, _, h | .Store32 _ _, _, h | .StoreByte _ _, _, h | .Call _ _ _, _, h
  | .DecCall _ _ _ _ _, _, h | .ExtCall _ _ _ _ _, _, h | .Raise _ _, _, h
  | .ShMemLoad _ _ _ _, _, h | .ShMemStore _ _ _, _, h => by simp [safeProg] at h

/-- A checked statement never meets the unmodelled shared memory: its run is defined. -/
theorem safe_total : ∀ (p : Pan.Prog) (s : PanState) (Γ : ShapeEnv), safeProg Γ p = true →
    ∃ r, Pan.evaluate p s = .ok r := by
  refine prog_clock_induction _ ?_
  intro p s ihc ihs Γ hsafe
  cases p with
  | Skip | Annot _ _ | Break | Continue | Tick =>
    rw [Pan.evaluate]; (repeat' split) <;> exact ⟨_, rfl⟩
  | Assign k x e =>
    rw [Pan.evaluate]; (repeat' split) <;> exact ⟨_, rfl⟩
  | Store d e => rw [Pan.evaluate]; (repeat' split) <;> exact ⟨_, rfl⟩
  | Return e => rw [Pan.evaluate]; (repeat' split) <;> exact ⟨_, rfl⟩
  | Dec v sh0 e body =>
    rw [safeProg] at hsafe
    rw [pan_evaluate_dec]
    cases hv : Pan.eval s e with
    | none => exact ⟨_, rfl⟩
    | some value =>
      cases he : typeExp Γ e with
      | none => rw [he] at hsafe; cases hsafe
      | some sh =>
        rw [he] at hsafe
        obtain ⟨r, hr⟩ := ihs body { s with locals := insert v value s.locals } (Nat.le_refl _)
          (by simp +arith) _ hsafe
        simp only [hr]
        exact ⟨_, rfl⟩
  | Seq a b =>
    rw [safeProg, Bool.and_eq_true] at hsafe
    rw [pan_evaluate_seq]
    obtain ⟨⟨r, s1⟩, hr⟩ := ihs a s (Nat.le_refl _) (by simp +arith) Γ hsafe.1
    rw [hr]
    cases r with
    | none => exact ihs b _ (Nat.min_le_left _ _) (by simp +arith) Γ hsafe.2
    | some _ => exact ⟨_, rfl⟩
  | If c a b =>
    rw [safeProg, Bool.and_eq_true, Bool.and_eq_true] at hsafe
    rw [pan_evaluate_if]
    split
    · rename_i w _
      by_cases hw : (w != 0) = true
      · simp only [hw, ↓reduceIte]; exact ihs a s (Nat.le_refl _) (by simp +arith) Γ hsafe.1.2
      · simp only [Bool.eq_false_iff.mpr hw, Bool.false_eq_true, ↓reduceIte]; exact ihs b s (Nat.le_refl _) (by simp +arith) Γ hsafe.2
    · exact ⟨_, rfl⟩
  | While c b =>
    have hsafe' := hsafe
    rw [safeProg, Bool.and_eq_true] at hsafe'
    rw [pan_evaluate_while]
    split
    · split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · rename_i hc0
          have hdec : (Pan.decClock s).clock < s.clock := by
            show s.clock - 1 < s.clock
            have : s.clock ≠ 0 := by simpa using hc0
            omega
          obtain ⟨⟨r, s1⟩, hr⟩ := ihc b (Pan.decClock s) hdec Γ hsafe'.2
          rw [hr]
          simp only
          split
          · exact ihc _ _ (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hdec) Γ hsafe
          · exact ihc _ _ (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hdec) Γ hsafe
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | Store32 _ _ | StoreByte _ _ | Call _ _ _ | DecCall _ _ _ _ _ | ExtCall _ _ _ _ _
  | Raise _ _ | ShMemLoad _ _ _ _ | ShMemStore _ _ _ =>
    simp [safeProg] at hsafe

/-- A result after which execution goes on in the same scope. -/
def Normal : Option PanResult → Prop
  | none | some .Break | some .Continue => True
  | _ => False

/-- A checked statement that completes normally, or by `break` or `continue`, leaves every local
in scope bound with its static shape. -/
theorem typed_preserved : ∀ (p : Pan.Prog) (s : PanState) (Γ : ShapeEnv)
    (res : Option PanResult) (s1 : PanState), safeProg Γ p = true → TypedLocals Γ s.locals →
    Pan.evaluate p s = .ok (res, s1) → Normal res → TypedLocals Γ s1.locals := by
  refine prog_clock_induction _ ?_
  intro p s ihc ihs Γ res s1 hsafe hΓ hev hn
  cases p with
  | Skip | Annot _ _ | Break | Continue =>
    rw [Pan.evaluate] at hev; cases hev; exact hΓ
  | Tick =>
    rw [Pan.evaluate] at hev
    split at hev
    · cases hev; exact hn.elim
    · cases hev; exact hΓ
  | Return e =>
    rw [Pan.evaluate] at hev
    split at hev
    · split at hev <;> (cases hev; exact hn.elim)
    · cases hev; exact hn.elim
  | Store d e =>
    rw [Pan.evaluate] at hev
    split at hev
    · split at hev
      · cases hev; exact hΓ
      · cases hev; exact hn.elim
    · cases hev; exact hn.elim
  | Assign k x e =>
    rw [Pan.evaluate] at hev
    split at hev
    · rename_i value _
      split at hev
      · rename_i hval
        cases hev
        cases k with
        | Global => simp [safeProg] at hsafe
        | Local =>
          obtain ⟨old, hold, hsh⟩ := isValidValue_local hval
          show TypedLocals Γ (insert x value s.locals)
          intro y sh hy
          by_cases hyx : y = x
          · subst hyx
            obtain ⟨v', hv', hsh'⟩ := hΓ y sh hy
            rw [hold] at hv'
            cases hv'
            exact ⟨value, lookup_insert_self _ _ _, hsh.trans hsh'⟩
          · rw [lookup_insert_ne hyx]
            exact hΓ y sh hy
      · cases hev; exact hn.elim
    · cases hev; exact hn.elim
  | Dec v sh0 e body =>
    rw [safeProg] at hsafe
    rw [pan_evaluate_dec] at hev
    cases he : typeExp Γ e with
    | none => rw [he] at hsafe; cases hsafe
    | some sh =>
      rw [he] at hsafe
      cases hv : Pan.eval s e with
      | none => rw [hv] at hev; cases hev; exact hn.elim
      | some value =>
        rw [hv] at hev
        simp only at hev
        have hsh := eval_shape hΓ e sh value he hv
        cases hb : Pan.evaluate body { s with locals := insert v value s.locals } with
        | error m => rw [hb] at hev; cases hev
        | ok pr =>
          obtain ⟨r, st⟩ := pr
          rw [hb] at hev
          cases hev
          have hst := ihs body { s with locals := insert v value s.locals } (Nat.le_refl _)
            (by simp +arith) (insert v sh Γ) _ st hsafe
            (by rw [← hsh]; exact typedLocals_insert hΓ v value) hb hn
          show TypedLocals Γ (Pan.restoreLocal s.locals v st.locals)
          intro x shx hx
          by_cases hxv : x = v
          · subst hxv
            obtain ⟨old, hold, hsho⟩ := hΓ x shx hx
            refine ⟨old, ?_, hsho⟩
            unfold Pan.restoreLocal
            rw [hold]
            exact lookup_insert_self _ _ _
          · rw [pan_lookup_restoreLocal_ne hxv]
            exact hst x shx (by rw [lookup_insert_ne hxv]; exact hx)
  | Seq a b =>
    rw [safeProg, Bool.and_eq_true] at hsafe
    rw [pan_evaluate_seq] at hev
    cases ha : Pan.evaluate a s with
    | error m => rw [ha] at hev; cases hev
    | ok pr =>
      obtain ⟨r, raw⟩ := pr
      rw [ha] at hev
      cases r with
      | none =>
        simp only at hev
        have hraw := ihs a s (Nat.le_refl _) (by simp +arith) Γ none raw hsafe.1 hΓ ha trivial
        exact ihs b (Pan.fixClock s raw) (Nat.min_le_left _ _) (by simp +arith) Γ res s1 hsafe.2
          hraw hev hn
      | some r' =>
        simp only at hev
        cases hev
        exact ihs a s (Nat.le_refl _) (by simp +arith) Γ _ raw hsafe.1 hΓ ha hn
  | If c a b =>
    rw [safeProg, Bool.and_eq_true, Bool.and_eq_true] at hsafe
    rw [pan_evaluate_if] at hev
    split at hev
    · rename_i w _
      by_cases hw : (w != 0) = true
      · simp only [hw, ↓reduceIte] at hev
        exact ihs a s (Nat.le_refl _) (by simp +arith) Γ res s1 hsafe.1.2 hΓ hev hn
      · simp only [Bool.eq_false_iff.mpr hw, Bool.false_eq_true, ↓reduceIte] at hev
        exact ihs b s (Nat.le_refl _) (by simp +arith) Γ res s1 hsafe.2 hΓ hev hn
    · cases hev; exact hn.elim
  | While c b =>
    have hsafe' := hsafe
    rw [safeProg, Bool.and_eq_true] at hsafe'
    rw [pan_evaluate_while] at hev
    split at hev
    · split at hev
      · cases hev; exact hΓ
      · split at hev
        · cases hev; exact hn.elim
        · rename_i hc0
          have hdec : (Pan.decClock s).clock < s.clock := by
            show s.clock - 1 < s.clock
            have : s.clock ≠ 0 := by simpa using hc0
            omega
          cases hb : Pan.evaluate b (Pan.decClock s) with
          | error m => rw [hb] at hev; cases hev
          | ok pr =>
            obtain ⟨r, raw⟩ := pr
            rw [hb] at hev
            simp only at hev
            have hlt : (Pan.fixClock (Pan.decClock s) raw).clock < s.clock :=
              Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hdec
            split at hev
            · have hraw := ihc b _ hdec Γ _ raw hsafe'.2 hΓ hb trivial
              exact ihc _ _ hlt Γ res s1 hsafe hraw hev hn
            · have hraw := ihc b _ hdec Γ _ raw hsafe'.2 hΓ hb trivial
              exact ihc _ _ hlt Γ res s1 hsafe hraw hev hn
            · cases hev
              exact ihc b _ hdec Γ _ raw hsafe'.2 hΓ hb trivial
            · rename_i r' hnc hnn hnb
              cases hev
              cases res with
              | none => exact absurd rfl hnn
              | some r'' =>
                cases r'' with
                | Continue => exact absurd rfl hnc
                | Break => exact absurd rfl hnb
                | _ => exact hn.elim
    · cases hev; exact hn.elim
  | Store32 _ _ | StoreByte _ _ | Call _ _ _ | DecCall _ _ _ _ _ | ExtCall _ _ _ _ _
  | Raise _ _ | ShMemLoad _ _ _ _ | ShMemStore _ _ _ =>
    simp [safeProg] at hsafe

end PanZk.Pancake.Compile
