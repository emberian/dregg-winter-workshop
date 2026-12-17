import Dsig.Sheetpan.Gates
import Dsig.Sheetpan.RegionSem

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

theorem ofList_eval {α β : Type} (inst : List Nat → List Nat → α → β) (env : List Nat) :
    ∀ xs : List α, (ofList xs).eval inst ps env = xs.map (inst ps env)
  | [] => rfl
  | x :: xs => by simp only [ofList, Many.eval, List.map_cons, ofList_eval inst env xs]; rfl

end Dsig.Sheetpan.GatesSound
