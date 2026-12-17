import Dsig.Sidecar.Compile

/-!
# `Dsig.Sidecar.Expr` — field expressions over input slots, and zero checks of them

A circuit whose every check is a low-degree identity between committed input slots is written as
a list of *residuals*: expressions `Ex` over the slots (`var s` is input slot `s`) that must
vanish. `zeroGadget es` compiles them into one `Gadget.prog`: the slots the expressions read
become the program's inputs, each expression becomes straight-line instructions (`emit`), and its
result register is asserted zero.

`zeroGadget_sound`: whenever the gadget's meaning holds (`compile_sound` gives this on every
input on which the compiled circuit holds), every residual evaluates (`ev`) to zero on the input.
Expressions are evaluated by a ring homomorphism from syntax, so a residual built by the
symbolic tower arithmetic (`Dsig.Sidecar.Bls.Tower`) evaluates to the specification's own
arithmetic by rewriting, never by unfolding the instructions.
-/

namespace Dsig.Sidecar

open Dsig.Curves.FieldProg

set_option autoImplicit false

/-- A field expression over input slots. -/
inductive Ex where
  | var (s : Nat)
  | const (c : Nat)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  deriving Repr, Inhabited, DecidableEq

namespace Ex

/-- `a + b`, dropping a zero summand. -/
def mkAdd (a b : Ex) : Ex := if a = const 0 then b else if b = const 0 then a else add a b
/-- `a - b`, dropping a zero subtrahend. -/
def mkSub (a b : Ex) : Ex := if b = const 0 then a else sub a b
/-- `a * b`, folding a zero or a one factor. -/
def mkMul (a b : Ex) : Ex :=
  if a = const 0 ∨ b = const 0 then const 0 else if a = const 1 then b else if b = const 1 then a else mul a b
/-- `-a` as `0 - a`. -/
def mkNeg (a : Ex) : Ex := if a = const 0 then a else sub (const 0) a

instance : Add Ex := ⟨mkAdd⟩
instance : Sub Ex := ⟨mkSub⟩
instance : Mul Ex := ⟨mkMul⟩
instance : Neg Ex := ⟨mkNeg⟩
instance (n : Nat) : OfNat Ex n := ⟨const n⟩

variable {q : Nat} [NeZero q]

/-- The value of an expression when slot `s` holds `V s`. -/
def ev (V : Nat → Fin q) : Ex → Fin q
  | var s => V s
  | const c => Fin.ofNat q c
  | add a b => ev V a + ev V b
  | sub a b => ev V a - ev V b
  | mul a b => ev V a * ev V b

theorem ofNat_zero' : Fin.ofNat q 0 = 0 := Fin.ext (by simp)
theorem ofNat_one' : Fin.ofNat q 1 = 1 := rfl

@[simp] theorem ev_var (V : Nat → Fin q) (s : Nat) : ev V (var s) = V s := rfl
@[simp] theorem ev_const (V : Nat → Fin q) (c : Nat) : ev V (const c) = Fin.ofNat q c := rfl
@[simp] theorem ev_ofNat (V : Nat → Fin q) (n : Nat) : ev V (OfNat.ofNat n : Ex) = Fin.ofNat q n := rfl
@[simp] theorem ev_zero (V : Nat → Fin q) : ev V (0 : Ex) = 0 := ofNat_zero'
@[simp] theorem ev_one (V : Nat → Fin q) : ev V (1 : Ex) = 1 := rfl
@[simp] theorem ev_add (V : Nat → Fin q) (a b : Ex) : ev V (a + b) = ev V a + ev V b := by
  show ev V (mkAdd a b) = _
  unfold mkAdd; split
  · next h => subst h; simp only [ev, ofNat_zero']; grind
  · split
    · next h => subst h; simp only [ev, ofNat_zero']; grind
    · rfl
@[simp] theorem ev_sub (V : Nat → Fin q) (a b : Ex) : ev V (a - b) = ev V a - ev V b := by
  show ev V (mkSub a b) = _
  unfold mkSub; split
  · next h => subst h; simp only [ev, ofNat_zero']; grind
  · rfl
@[simp] theorem ev_mul (V : Nat → Fin q) (a b : Ex) : ev V (a * b) = ev V a * ev V b := by
  show ev V (mkMul a b) = _
  unfold mkMul; split
  · next h => rcases h with h | h <;> subst h <;> simp only [ev, ofNat_zero'] <;> grind
  · split
    · next h => subst h; simp only [ev, ofNat_one']; grind
    · split
      · next h => subst h; simp only [ev, ofNat_one']; grind
      · rfl
@[simp] theorem ev_neg (V : Nat → Fin q) (a : Ex) : ev V (-a) = -ev V a := by
  show ev V (mkNeg a) = _
  unfold mkNeg; split
  · next h => subst h; simp only [ev, ofNat_zero']; grind
  · simp only [ev, ofNat_zero']; grind

/-- The slots an expression reads. -/
def vars : Ex → List Nat
  | var s => [s]
  | const _ => []
  | add a b | sub a b | mul a b => vars a ++ vars b

/-- Rename the slots. -/
def ren (f : Nat → Nat) : Ex → Ex
  | var s => var (f s)
  | const c => const c
  | add a b => add (ren f a) (ren f b)
  | sub a b => sub (ren f a) (ren f b)
  | mul a b => mul (ren f a) (ren f b)

theorem ev_congr {V V' : Nat → Fin q} : ∀ (e : Ex), (∀ s ∈ vars e, V s = V' s) → ev V e = ev V' e
  | var s, h => h s (by simp [vars])
  | const _, _ => rfl
  | add a b, h | sub a b, h | mul a b, h => by
    simp only [ev, ev_congr a (fun s hs => h s (by simp [vars, hs])),
      ev_congr b (fun s hs => h s (by simp [vars, hs]))]

theorem ev_ren (V : Nat → Fin q) (f : Nat → Nat) : ∀ e : Ex, ev V (ren f e) = ev (V ∘ f) e
  | var _ => rfl
  | const _ => rfl
  | add a b | sub a b | mul a b => by simp only [ren, ev, ev_ren V f a, ev_ren V f b]

theorem vars_ren (f : Nat → Nat) : ∀ e : Ex, vars (ren f e) = (vars e).map f
  | var _ => rfl
  | const _ => rfl
  | add a b | sub a b | mul a b => by simp only [ren, vars, vars_ren f a, vars_ren f b, List.map_append]

/-! ## Instructions -/

/-- Instructions computing `e` after `n` registers, and the register holding it: a slot reads
no instruction, every other node appends one. -/
def emit : Nat → Ex → List FOp × Nat
  | _, var r => ([], r)
  | n, const c => ([.const c], n)
  | n, add a b =>
    let A := emit n a
    let B := emit (n + A.1.length) b
    (A.1 ++ B.1 ++ [.add A.2 B.2], n + A.1.length + B.1.length)
  | n, sub a b =>
    let A := emit n a
    let B := emit (n + A.1.length) b
    (A.1 ++ B.1 ++ [.sub A.2 B.2], n + A.1.length + B.1.length)
  | n, mul a b =>
    let A := emit n a
    let B := emit (n + A.1.length) b
    (A.1 ++ B.1 ++ [.mul A.2 B.2], n + A.1.length + B.1.length)

/-- No instruction is a selection. -/
def NoSel (ops : List FOp) : Prop := ∀ op ∈ ops, ∀ s k i j, op ≠ .sel s k i j

theorem noSel_append {a b : List FOp} (ha : NoSel a) (hb : NoSel b) : NoSel (a ++ b) := by
  intro op h; rcases List.mem_append.1 h with h | h
  · exact ha op h
  · exact hb op h

theorem emit_noSel : ∀ (n : Nat) (e : Ex), NoSel (emit n e).1
  | _, var _ => fun _ h => nomatch h
  | _, const _ => fun _ h => by simp [emit] at h; subst h; intro _ _ _ _ h; cases h
  | n, add a b | n, sub a b | n, mul a b =>
    noSel_append (noSel_append (emit_noSel n a) (emit_noSel _ b))
      (fun _ h => by simp at h; subst h; intro _ _ _ _ h; cases h)

theorem getD_append_left {vs xs : List (Fin q)} {r : Nat} (h : r < vs.length) :
    (vs ++ xs).getD r 0 = vs.getD r 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_self (vs : List (Fin q)) (x : Fin q) : (vs ++ [x]).getD vs.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

/-- What the instructions of `emit n e` do, after registers `vs` with `n = |vs|` and every slot
of `e` below `n`: they append values, and the result register holds `ev` of `e` on `vs`. -/
theorem emit_spec (w : Nat → BitVec 64) : ∀ (e : Ex) (vs : List (Fin q)),
    (∀ r ∈ vars e, r < vs.length) →
    ∃ xs, evalProg w vs (emit vs.length e).1 = vs ++ xs ∧
      (emit vs.length e).2 < vs.length + xs.length ∧
      (vs ++ xs).getD (emit vs.length e).2 0 = ev (fun r => vs.getD r 0) e
  | var r, vs, h => ⟨[], by simp [emit, evalProg], by simpa [emit, vars] using h r (by simp [vars]),
      by simp [emit]⟩
  | const c, vs, _ => ⟨[Fin.ofNat q c], by simp [emit, evalProg, evalOp], by simp [emit],
      by simp only [emit, getD_snoc_self, ev]⟩
  | add a b, vs, h => by
    obtain ⟨xa, ea, la, va⟩ := emit_spec w a vs (fun r hr => h r (by simp [vars, hr]))
    have hlA : (emit vs.length a).1.length = xa.length := by
      have := congrArg List.length ea
      rw [evalProg_length] at this; simp at this; omega
    obtain ⟨xb, eb, lb, vb⟩ := emit_spec w b (vs ++ xa)
      (fun r hr => by have := h r (by simp [vars, hr]); simp; omega)
    simp only [List.length_append] at eb lb vb
    have hlB : (emit (vs.length + xa.length) b).1.length = xb.length := by
      have := congrArg List.length eb
      rw [evalProg_length] at this; simp at this; omega
    have vb' : (vs ++ (xa ++ xb)).getD (emit (vs.length + xa.length) b).2 0 =
        ev (fun r => vs.getD r 0) b := by
      rw [← List.append_assoc, vb]
      exact ev_congr b fun s hs => getD_append_left (h s (by simp [vars, hs]))
    have va' : (vs ++ (xa ++ xb)).getD (emit vs.length a).2 0 = ev (fun r => vs.getD r 0) a := by
      rw [← List.append_assoc, getD_append_left (by simpa using la), va]
    refine ⟨xa ++ xb ++ [ev (fun r => vs.getD r 0) (add a b)], ?_, ?_, ?_⟩
    all_goals simp only [emit, evalProg_append, ea, hlA, eb, hlB, List.length_append]
    · simp only [evalProg, evalOp, List.append_assoc, va', vb']; rfl
    · simp; omega
    · rw [show vs.length + xa.length + xb.length = (vs ++ (xa ++ xb)).length by simp; omega,
        ← List.append_assoc vs, ← List.append_assoc vs, getD_snoc_self]
  | sub a b, vs, h => by
    obtain ⟨xa, ea, la, va⟩ := emit_spec w a vs (fun r hr => h r (by simp [vars, hr]))
    have hlA : (emit vs.length a).1.length = xa.length := by
      have := congrArg List.length ea
      rw [evalProg_length] at this; simp at this; omega
    obtain ⟨xb, eb, lb, vb⟩ := emit_spec w b (vs ++ xa)
      (fun r hr => by have := h r (by simp [vars, hr]); simp; omega)
    simp only [List.length_append] at eb lb vb
    have hlB : (emit (vs.length + xa.length) b).1.length = xb.length := by
      have := congrArg List.length eb
      rw [evalProg_length] at this; simp at this; omega
    have vb' : (vs ++ (xa ++ xb)).getD (emit (vs.length + xa.length) b).2 0 =
        ev (fun r => vs.getD r 0) b := by
      rw [← List.append_assoc, vb]
      exact ev_congr b fun s hs => getD_append_left (h s (by simp [vars, hs]))
    have va' : (vs ++ (xa ++ xb)).getD (emit vs.length a).2 0 = ev (fun r => vs.getD r 0) a := by
      rw [← List.append_assoc, getD_append_left (by simpa using la), va]
    refine ⟨xa ++ xb ++ [ev (fun r => vs.getD r 0) (sub a b)], ?_, ?_, ?_⟩
    all_goals simp only [emit, evalProg_append, ea, hlA, eb, hlB, List.length_append]
    · simp only [evalProg, evalOp, List.append_assoc, va', vb']; rfl
    · simp; omega
    · rw [show vs.length + xa.length + xb.length = (vs ++ (xa ++ xb)).length by simp; omega,
        ← List.append_assoc vs, ← List.append_assoc vs, getD_snoc_self]
  | mul a b, vs, h => by
    obtain ⟨xa, ea, la, va⟩ := emit_spec w a vs (fun r hr => h r (by simp [vars, hr]))
    have hlA : (emit vs.length a).1.length = xa.length := by
      have := congrArg List.length ea
      rw [evalProg_length] at this; simp at this; omega
    obtain ⟨xb, eb, lb, vb⟩ := emit_spec w b (vs ++ xa)
      (fun r hr => by have := h r (by simp [vars, hr]); simp; omega)
    simp only [List.length_append] at eb lb vb
    have hlB : (emit (vs.length + xa.length) b).1.length = xb.length := by
      have := congrArg List.length eb
      rw [evalProg_length] at this; simp at this; omega
    have vb' : (vs ++ (xa ++ xb)).getD (emit (vs.length + xa.length) b).2 0 =
        ev (fun r => vs.getD r 0) b := by
      rw [← List.append_assoc, vb]
      exact ev_congr b fun s hs => getD_append_left (h s (by simp [vars, hs]))
    have va' : (vs ++ (xa ++ xb)).getD (emit vs.length a).2 0 = ev (fun r => vs.getD r 0) a := by
      rw [← List.append_assoc, getD_append_left (by simpa using la), va]
    refine ⟨xa ++ xb ++ [ev (fun r => vs.getD r 0) (mul a b)], ?_, ?_, ?_⟩
    all_goals simp only [emit, evalProg_append, ea, hlA, eb, hlB, List.length_append]
    · simp only [evalProg, evalOp, List.append_assoc, va', vb']; rfl
    · simp; omega
    · rw [show vs.length + xa.length + xb.length = (vs ++ (xa ++ xb)).length by simp; omega,
        ← List.append_assoc vs, ← List.append_assoc vs, getD_snoc_self]

/-- Instructions for a list of expressions, one after another, and their result registers. -/
def emitList : Nat → List Ex → List FOp × List Nat
  | _, [] => ([], [])
  | n, e :: es =>
    let A := emit n e
    let B := emitList (n + A.1.length) es
    (A.1 ++ B.1, A.2 :: B.2)

theorem emitList_noSel : ∀ (n : Nat) (es : List Ex), NoSel (emitList n es).1
  | _, [] => fun _ h => nomatch h
  | n, e :: es => noSel_append (emit_noSel n e) (emitList_noSel _ es)

/-- Every expression of the list has a result register holding its value. -/
theorem emitList_spec (w : Nat → BitVec 64) : ∀ (es : List Ex) (vs : List (Fin q)),
    (∀ e ∈ es, ∀ r ∈ vars e, r < vs.length) →
    ∃ xs, evalProg w vs (emitList vs.length es).1 = vs ++ xs ∧
      ∀ e ∈ es, ∃ r ∈ (emitList vs.length es).2, (vs ++ xs).getD r 0 = ev (fun r => vs.getD r 0) e
  | [], vs, _ => ⟨[], by simp [emitList, evalProg], fun _ h => nomatch h⟩
  | e :: es, vs, h => by
    obtain ⟨xa, ea, la, va⟩ := emit_spec w e vs (h e (List.mem_cons_self ..))
    have hlA : (emit vs.length e).1.length = xa.length := by
      have := congrArg List.length ea
      rw [evalProg_length] at this; simp at this; omega
    obtain ⟨xb, eb, vb⟩ := emitList_spec w es (vs ++ xa)
      (fun e' he r hr => by have := h e' (List.mem_cons_of_mem _ he) r hr; simp; omega)
    simp only [List.length_append] at eb vb
    refine ⟨xa ++ xb, ?_, fun e' he => ?_⟩
    · simp only [emitList, evalProg_append, ea, hlA, eb, List.append_assoc]
    · rcases List.mem_cons.1 he with rfl | he
      · refine ⟨(emit vs.length e').2, by simp [emitList], ?_⟩
        rw [← List.append_assoc, getD_append_left (by simpa using la), va]
      · obtain ⟨r, hr, hv⟩ := vb e' he
        refine ⟨r, by simp only [emitList, hlA, List.mem_cons]; exact Or.inr hr, ?_⟩
        rw [← List.append_assoc, hv]
        exact ev_congr e' fun s hs =>
          getD_append_left (h e' (List.mem_cons_of_mem _ he) s hs)

end Ex

/-! ## The zero-check gadget -/

open Ex

/-- The slots the expressions read, each once. -/
def slotsOf (es : List Ex) : List Nat := (es.flatMap vars).eraseDups

theorem mem_slotsOf {es : List Ex} {e : Ex} (he : e ∈ es) {s : Nat} (hs : s ∈ vars e) : s ∈ slotsOf es := by
  unfold slotsOf
  rw [List.mem_eraseDups]
  exact List.mem_flatMap.2 ⟨e, he, hs⟩

/-- **Zero checks**: every expression of `es` vanishes. The program's inputs are the slots the
expressions read; slot `s` is register `idxOf s`. -/
def zeroGadget {q : Nat} (es : List Ex) : Gadget q :=
  let ins := slotsOf es
  let r := emitList ins.length (es.map (ren (fun s => ins.idxOf s)))
  .prog ins r.1 [] r.2

variable {q : Nat} [NeZero q]

theorem getD_map_idxOf (input : Nat → Fin q) {ins : List Nat} {s : Nat} (h : s ∈ ins) :
    (ins.map input).getD (ins.idxOf s) 0 = input s := by
  have hl : ins.idxOf s < ins.length := List.idxOf_lt_length_of_mem h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
    Option.map_some, Option.getD_some, List.getElem_idxOf]

/-- **Soundness of zero checks.** If the gadget's meaning holds on `input`, every expression of
`es` evaluates to zero there. -/
theorem zeroGadget_sound {bit : Nat → Nat → Nat} {input : Nat → Fin q} {es : List Ex}
    (h : (zeroGadget es : Gadget q).Sem bit input) : ∀ e ∈ es, ev input e = 0 := by
  intro e he
  simp only [zeroGadget, Gadget.Sem] at h
  have hsel : SelBool bit input (emitList (slotsOf es).length
      (es.map (ren (fun s => (slotsOf es).idxOf s)))).1 := by
    intro op hop s k i j hop' _
    exact absurd hop' (emitList_noSel _ _ op hop s k i j)
  have hz := (h hsel).2
  have hlen : ((slotsOf es).map input).length = (slotsOf es).length := by simp
  obtain ⟨xs, ex, hv⟩ := emitList_spec (wOf bit input)
    (es.map (ren (fun s => (slotsOf es).idxOf s))) ((slotsOf es).map input) (by
      intro e' he' r hr
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he'
      rw [vars_ren, List.mem_map] at hr
      obtain ⟨s, hs, rfl⟩ := hr
      rw [hlen]
      exact List.idxOf_lt_length_of_mem (mem_slotsOf he0 hs))
  rw [hlen] at ex hv
  obtain ⟨r, hr, hval⟩ := hv _ (List.mem_map_of_mem he)
  have h0 := hz r hr
  rw [ex, hval, ev_ren] at h0
  rw [← h0]
  exact ev_congr e fun s hs => (getD_map_idxOf input (mem_slotsOf he hs)).symm

end Dsig.Sidecar
