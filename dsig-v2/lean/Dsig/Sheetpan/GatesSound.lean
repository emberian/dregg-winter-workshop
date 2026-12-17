import Dsig.Sheetpan.Gates
import Dsig.Sheetpan.RegionSem
import Dsig.Spine.Sumcheck

/-!
# `Dsig.Sheetpan.GatesSound`: what the rows of `Dsig.Sheetpan.Gates` state

Over any commutative ring `F` with a lawful reading of table words
(`Decode.Lawful`), at parameter words `ps`: `X i` is slot `i` of `main`,
`V e` the slot an expression names, `pv k` the slot parameter word `k`
names, and `val s` the value of a form. A satisfied `gate a b c dst` makes
`X dst = val a * val b + val c` (`gate_spec`), a satisfied `check a b c`
makes `val a * val b + val c = 0` (`check_spec`), and the rows of `prod`
make its result the product of its factors (`prod_spec`); the product of
`eqFactors xs ys` is `eqProd 1 xs ys`, the multilinear equality polynomial
in characteristic two (`factors_prod`).
-/

namespace Dsig.Sheetpan.GatesSound

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Gates

set_option autoImplicit false

section spec
variable {F : Type} [CommRing F]

/-- `Π_j (o + x_j + y_j)`; with `o = 1` in characteristic two, the
    multilinear equality polynomial `eq_eval(x, y)`. -/
def eqProd (o : F) : List F → List F → F
  | x :: xs, y :: ys => (o + x + y) * eqProd o xs ys
  | _, _ => 1

/-- `Π xs`. -/
def listProd (xs : List F) : F := xs.foldr (· * ·) 1

/-- `Σ_k g^k x_k`, by Horner's rule. -/
def hornerEval (g : F) : List F → F
  | [] => 0
  | x :: xs => x + g * hornerEval g xs

/-- A Horner fold over a reversed list, from a last element `y`. -/
theorem hornerEval_append (g y : F) : ∀ xs : List F,
    hornerEval g (xs ++ [y]) = (xs.reverse).foldl (fun a x => g * a + x) y
  | [] => by simp [hornerEval]; grind
  | x :: xs => by
    simp only [List.cons_append, hornerEval, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, hornerEval_append g y xs]; grind

/-- In characteristic two, `poly::eq_eval` (`Sumcheck.eqEval`) is `eqProd 1`. -/
theorem eqEval_eq (h2 : ∀ x : F, x + x = 0) : ∀ xs ys : List F,
    Dsig.Spine.Sumcheck.eqEval xs ys = eqProd 1 xs ys
  | x :: xs, y :: ys => by
    rw [Dsig.Spine.Sumcheck.eqEval, eqProd, eqEval_eq h2 xs ys]
    have := h2 x; have := h2 y; have := h2 (x * y)
    congr 1; grind
  | [], _ => by simp [Dsig.Spine.Sumcheck.eqEval, eqProd]
  | _ :: _, [] => by simp [Dsig.Spine.Sumcheck.eqEval, eqProd]

end spec

/-! ## Cells of `main` -/

variable {F : Type} [CommRing F] (d : Decode F) (w : Seg) (ps : List Nat)

/-- Slot `i` of `main`. -/
def X (i : Nat) : F := cell d 9 w (i / 512) (i % 512)
def V (e : Ex) : F := X d w (e.eval ps [])
/-- The slot parameter word `k` names. -/
def pv (k : Nat) : F := X d w (ps.getD k 0)
def T (c : Limbs) : F := Limbs.eval d c
def val (s : SL) : F := s.1.foldr (fun e acc => V d w ps e + acc) (T d s.2)

variable {d w ps}

/-! ## One row at a time -/

theorem T_zero (hd : d.Lawful) : T d ({} : Limbs) = 0 := hd.zero

theorem at_eval (hd : d.Lawful) (e : Ex) :
    Term.eval d 9 w 0 ((atT e).inst ps []) = V d w ps e := by
  cases e <;> simp [atT, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, hd.frob, V, X, Ex.eval] <;> grind

theorem val_split (ts : List Ex) (c : Limbs) :
    val d w ps (ts, c) = ts.foldr (fun e acc => V d w ps e + acc) 0 + T d c := by
  induction ts with
  | nil => simp [val]; grind
  | cons x xs ih => simp only [val, List.foldr_cons] at ih ⊢; rw [ih]; grind

theorem val_cons (x : Ex) (xs : List Ex) (c : Limbs) :
    val d w ps (x :: xs, c) = V d w ps x + val d w ps (xs, c) := rfl

theorem val_append1 (xs : List Ex) (y : Ex) (c : Limbs) :
    val d w ps (xs ++ [y], c) = val d w ps (xs, c) + V d w ps y := by
  rw [val_split, val_split]; simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
  generalize V d w ps y = a
  induction xs with
  | nil => simp; grind
  | cons x xs ih => simp only [List.foldr_cons]; grind

theorem val_nil (hd : d.Lawful) : val d w ps (sl []) = 0 := T_zero hd
theorem val_one (hd : d.Lawful) (e : Ex) : val d w ps (sl [e]) = V d w ps e := by
  simp [sl, val, T_zero hd] <;> grind
theorem val_two (hd : d.Lawful) (a b : Ex) : val d w ps (sl [a, b]) = V d w ps a + V d w ps b := by
  simp [sl, val, T_zero hd] <;> grind
theorem val_cst (c : Limbs) : val d w ps (cst c) = T d c := rfl

theorem lin_eval (hd : d.Lawful) (s : SL) :
    Lin.eval d 9 w 0 ((toT s).inst ps []) = val d w ps s := by
  obtain ⟨ts, c⟩ := s
  simp only [toT, TLin.inst, ite_true]
  rw [Lin.eval_canon d hd]
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    simp only [Lin.eval, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, at_eval hd, val_cons]

/-- A satisfied `gate` defines its destination. -/
theorem gate_spec (hd : d.Lawful) (a b c : SL) (dst : Nat)
    (h : ((gate a b c dst).inst ps []).Holds d 9 w) :
    X d w dst = val d w ps a * val d w ps b + val d w ps c := by
  have row := h 0 (by simp [gate, TRow.inst]) (by simp [gate, TRow.inst])
  simp only [gate, TRow.inst, lin_eval hd, val_append1] at row
  have e : V d w ps (.lit dst) = X d w dst := rfl
  rw [e] at row
  have := hd.char2 (val d w ps a * val d w ps b + val d w ps c)
  grind

/-- A satisfied `check`. -/
theorem check_spec (hd : d.Lawful) (a b c : SL) (h : ((check a b c).inst ps []).Holds d 9 w) :
    val d w ps a * val d w ps b + val d w ps c = 0 := by
  have row := h 0 (by simp [check, TRow.inst]) (by simp [check, TRow.inst])
  simpa only [check, TRow.inst, lin_eval hd] using row

theorem eq_of_add (hd : d.Lawful) {x y : F} (h : x + y = 0) : y = x := by
  have := hd.char2 x; grind

abbrev AllHold (rows : List TRow) : Prop := ∀ r ∈ rows, (r.inst ps []).Holds d 9 w

theorem prod_spec (hd : d.Lawful) : ∀ (fs : List SL) (acc : SL) (n : Nat),
    AllHold (d := d) (w := w) (ps := ps) (prod acc fs n).1 →
    val d w ps (prod acc fs n).2 = fs.foldl (fun x f => x * val d w ps f) (val d w ps acc)
  | [], _, _, _ => rfl
  | f :: fs, acc, n, h => by
    have h0 := gate_spec hd acc f (sl []) n (h _ (by simp [prod]))
    have ih := prod_spec hd fs (sl [.lit n]) (n + 1) (fun r hr => h r (by simp [prod, hr]))
    simp only [prod, List.foldl_cons]
    rw [ih, val_one hd]
    have e : V d w ps (.lit n) = X d w n := rfl
    rw [e, h0, val_nil hd]; congr 1; grind

theorem foldl_mul (g : SL → F) : ∀ (fs : List SL) (c : F),
    fs.foldl (fun x f => x * g f) c = c * fs.foldr (fun f acc => g f * acc) 1
  | [], c => by simp; grind
  | f :: fs, c => by simp only [List.foldl_cons, List.foldr_cons]; rw [foldl_mul g fs]; grind

theorem factors_prod : ∀ (xs ys : List Ex),
    (eqFactors xs ys).foldr (fun f acc => val d w ps f * acc) 1 =
      eqProd (T d one) (xs.map (V d w ps)) (ys.map (V d w ps))
  | [], _ => by simp [eqFactors, eqProd]
  | _ :: _, [] => by simp [eqFactors, eqProd]
  | x :: xs, y :: ys => by
    have ih := factors_prod xs ys
    simp only [eqFactors] at ih ⊢
    simp only [List.zip_cons_cons, List.map_cons, List.foldr_cons, eqProd]
    rw [ih, val_cons, val_cons]
    simp only [val]; grind


theorem getD_map {α : Type} (f : α → F) (l : List α) (a : α) (i : Nat) (hi : i < l.length) :
    f (l.getD i a) = (l.map f).getD i 0 := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem ofList_eval_le {α β : Type} (inst : List Nat → List Nat → α → β) (env : List Nat) :
    ∀ (n : Nat) (xs : List α), xs.length ≤ n → (ofList xs).eval inst ps env = xs.map (inst ps env)
  | _, [], _ => by simp [ofList, Many.eval]
  | _, [x], _ => by simp [ofList, Many.eval]
  | 0, _ :: _ :: _, h => by simp at h
  | n + 1, x :: y :: rest, h => by
    have h1 : ((x :: y :: rest).take ((rest.length + 2) / 2)).length ≤ n := by simp at h ⊢; omega
    have h2 : ((x :: y :: rest).drop ((rest.length + 2) / 2)).length ≤ n := by simp at h ⊢; omega
    rw [ofList, Many.eval, ofList_eval_le inst env n _ h1, ofList_eval_le inst env n _ h2,
      ← List.map_append, List.take_append_drop]

theorem ofList_eval {α β : Type} (inst : List Nat → List Nat → α → β) (env : List Nat)
    (xs : List α) : (ofList xs).eval inst ps env = xs.map (inst ps env) :=
  ofList_eval_le inst env xs.length xs (Nat.le_refl _)


theorem allHold_append (a b : List TRow) :
    AllHold (d := d) (w := w) (ps := ps) (a ++ b) ↔
      AllHold (d := d) (w := w) (ps := ps) a ∧ AllHold (d := d) (w := w) (ps := ps) b := by
  simp only [AllHold, List.mem_append]
  exact ⟨fun h => ⟨fun r hr => h r (Or.inl hr), fun r hr => h r (Or.inr hr)⟩,
    fun h r hr => hr.elim (h.1 r) (h.2 r)⟩

theorem allHold_cons (r : TRow) (rs : List TRow) :
    AllHold (d := d) (w := w) (ps := ps) (r :: rs) ↔
      (r.inst ps []).Holds d 9 w ∧ AllHold (d := d) (w := w) (ps := ps) rs := by
  simp [AllHold]

/-- The rows of `eqRows` make its result the equality product. -/
theorem eqRows_spec (hd : d.Lawful) (xs ys : List Ex) (n : Nat) (hl : 0 < min xs.length ys.length)
    (h : AllHold (d := d) (w := w) (ps := ps) (eqRows xs ys n).1) :
    val d w ps (eqRows xs ys n).2 = eqProd (T d one) (xs.map (V d w ps)) (ys.map (V d w ps)) := by
  simp only [eqRows] at h ⊢
  rw [prod_spec hd _ _ _ h, foldl_mul, ← factors_prod]
  cases hc : eqFactors xs ys with
  | nil =>
    have := congrArg List.length hc
    simp only [eqFactors, List.length_map, List.length_zip, List.length_nil] at this; omega
  | cons f0 rest => simp only [List.headD_cons, List.tail_cons, List.foldr_cons]

/-- The rows of `prodRows` make its result the product of its slots. -/
theorem prodRows_spec (hd : d.Lawful) (x : Ex) (xs : List Ex) (n : Nat)
    (h : AllHold (d := d) (w := w) (ps := ps) (prodRows (x :: xs) n).1) :
    val d w ps (prodRows (x :: xs) n).2 = listProd ((x :: xs).map (V d w ps)) := by
  simp only [prodRows, List.headD_cons, List.tail_cons] at h ⊢
  rw [prod_spec hd _ _ _ h, foldl_mul, val_one hd]
  simp only [List.map_cons, listProd, List.foldr_cons, List.foldr_map]
  congr 1
  induction xs with
  | nil => rfl
  | cons y ys => simp only [List.foldr_cons, val_one hd]

/-- The rows of `horner` fold `acc := gamma * acc + x` over the list. -/
theorem horner_spec (hd : d.Lawful) (g : Ex) : ∀ (xs : List Ex) (acc : SL) (n : Nat),
    AllHold (d := d) (w := w) (ps := ps) (horner g xs acc n).1 →
    val d w ps (horner g xs acc n).2 =
      xs.foldl (fun a x => V d w ps g * a + V d w ps x) (val d w ps acc)
  | [], _, _, _ => rfl
  | x :: xs, acc, n, h => by
    have h0 := gate_spec hd (sl [g]) acc (sl [x]) n (h _ (by simp [horner]))
    have ih := horner_spec hd g xs (sl [.lit n]) (n + 1) (fun r hr => h r (by simp [horner, hr]))
    simp only [horner, List.foldl_cons]
    rw [ih, val_one hd]
    have e : V d w ps (.lit n) = X d w n := rfl
    rw [e, h0, val_one hd, val_one hd]

end Dsig.Sheetpan.GatesSound
