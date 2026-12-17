import Dsig.Sheetpan.Fft
import Dsig.Sheetpan.RegionSem

/-!
# `Dsig.Sheetpan.FftSound`: what the FFT-GKR finals compute

`accepts`: on every table satisfying `Fft.template` at parameter words `ps`
that name one of `Fft.profiles`, the values the parameter words point at
pass the final checks of `Radix4FftGkrSpec::verify` (`fft_gkr.rs`), layer
by layer from the codeword claim at `r0` (`Walk`), and the output slots hold
the codeword claim, the coefficient claim, `r0` and the coefficient point.
The subject is the template `dsig-sheetpan` loads, for all parameter words;
the twiddles are those `Fft` computes with `BinPcsVerify.twBases`.
-/

namespace Dsig.Sheetpan.FftSound

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fft

set_option autoImplicit false

/-! ## The checks of `Radix4FftGkrSpec::verify`, over any ring -/

section spec
variable {F : Type} [CommRing F]

/-- `Π_j (o + x_j + y_j)`; with `o = 1` in characteristic two, the
    multilinear equality polynomial `eq_eval(x, y)`. -/
def eqProd (o : F) : List F → List F → F
  | x :: xs, y :: ys => (o + x + y) * eqProd o xs ys
  | _, _ => 1

/-- `xs.enumerate().fold(acc, |acc, (u, x)| acc + x * B(j + u))`. -/
def interp (B : Nat → F) : Nat → List F → F → F
  | _, [], acc => acc
  | j, x :: xs, acc => interp B (j + 1) xs (acc + x * B j)

/-- The value `verify` requires of a layer's final claim, at point `r`,
    round challenges `rho` and finals `v00 v01 v10 v11`; `tw0 tw1` are the
    layer's two coset offsets, `B0 B1` its two twiddle bases and `o` one. -/
def layerClaim (tw0 tw1 o : F) (B0 B1 : Nat → F) (r rho : List F) (v00 v01 v10 v11 : F) : F :=
  let a := interp (fun u => B0 (u + 1)) 0 rho (r.getD 0 0 + tw0)
  let b := interp B1 0 rho tw1
  let k := r.getD 1 0 * B0 0
  let bU1 := b + r.getD 1 0
  let aU1k := a + k
  let c11 := a * bU1 + k * (b + o)
  eqProd o ((r.drop 2).take rho.length) rho * (v00 + bU1 * v01 + aU1k * v10 + c11 * v11)

/-- The next layer's claim from the four finals and two challenges. -/
def fold4 (β0 β1 v00 v01 v10 v11 : F) : F :=
  let lo := v00 + β0 * (v00 + v01)
  let hi := v10 + β0 * (v10 + v11)
  lo + β1 * (lo + hi)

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

/-- What the rows of layers `l, …, l + fuel - 1` and the outputs state,
    entering layer `l` at point `r` with claim `carried`: each layer's
    initial claim is the carried claim and its final claim is `layerClaim`;
    after the last layer the carried claim is the coefficient claim, and
    the outputs hold the claims, `r0` and the point's last `finalVars`
    coordinates, last first. -/
def Walk (p : Profile) : Nat → Nat → List F → F → Prop
  | _, 0, r, carried =>
    pv d w ps 6 = carried ∧ X d w cwOut = pv d w ps 5 ∧ X d w coeffsOut = pv d w ps 6 ∧
    (∀ i, i < p.d → X d w (r0Out + i) = pv d w ps (7 + i)) ∧
    ∀ i, i < p.finalVars → X d w (rCoeffsOut + i) = r.reverse.getD i 0
  | l, fuel + 1, r, carried =>
    let b := layerBase p l
    let rho := (List.range (p.q l)).map fun j => pv d w ps (b + 8 + j)
    let v := fun i => pv d w ps (b + 2 + i)
    let β := fun i => pv d w ps (b + 6 + i)
    pv d w ps b = carried ∧
    pv d w ps (b + 1) = layerClaim (T d (tw0 p l)) (T d (tw1 p l)) (T d one)
      (fun u => T d ((basis0 p l).getD u {})) (fun u => T d ((basis1 p l).getD u {})) r rho
      (v 0) (v 1) (v 2) (v 3) ∧
    Walk p (l + 1) fuel (rho ++ [β 0, β 1] ++ r.drop (p.q l + 2))
      (fold4 (β 0) (β 1) (v 0) (v 1) (v 2) (v 3))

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

/-! ## The product and the interpolation chains -/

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

theorem ab_spec (hd : d.Lawful) (b0 b1 : List Limbs) : ∀ (xs : List Ex) (j : Nat) (a b : SL) (n : Nat),
    AllHold (d := d) (w := w) (ps := ps) (abChain b0 b1 j xs a b n).1 →
    val d w ps (abChain b0 b1 j xs a b n).2.1 =
        interp (fun u => T d (b0.getD (u + 1) {})) j (xs.map (V d w ps)) (val d w ps a) ∧
      val d w ps (abChain b0 b1 j xs a b n).2.2 =
        interp (fun u => T d (b1.getD u {})) j (xs.map (V d w ps)) (val d w ps b)
  | [], _, _, _, _, _ => ⟨rfl, rfl⟩
  | x :: xs, j, a, b, n, h => by
    have ha := gate_spec hd (sl [x]) (cst (b0.getD (j + 1) {})) a n (h _ (by simp [abChain]))
    have hb := gate_spec hd (sl [x]) (cst (b1.getD j {})) b (n + 1) (h _ (by simp [abChain]))
    have ih := ab_spec hd b0 b1 xs (j + 1) (sl [.lit n]) (sl [.lit (n + 1)]) (n + 2)
      (fun r hr => h r (by simp [abChain, hr]))
    simp only [abChain, List.map_cons, interp]
    rw [ih.1, ih.2, val_one hd, val_one hd]
    have e1 : V d w ps (.lit n) = X d w n := rfl
    have e2 : V d w ps (.lit (n + 1)) = X d w (n + 1) := rfl
    rw [e1, e2, ha, hb, val_one hd, val_cst, val_cst]
    constructor <;> congr 1 <;> grind

theorem ab_b_const (b0 b1 : List Limbs) : ∀ (xs : List Ex) (x : Ex) (j : Nat) (a b : SL) (n : Nat),
    (abChain b0 b1 j (x :: xs) a b n).2.2.2 = {}
  | [], _, _, _, _, _ => rfl
  | y :: ys, _, j, _, _, n => ab_b_const b0 b1 ys y (j + 1) (sl [.lit n]) (sl [.lit (n + 1)]) (n + 2)

theorem foldl_mul (g : SL → F) : ∀ (fs : List SL) (c : F),
    fs.foldl (fun x f => x * g f) c = c * fs.foldr (fun f acc => g f * acc) 1
  | [], c => by simp; grind
  | f :: fs, c => by simp only [List.foldl_cons, List.foldr_cons]; rw [foldl_mul g fs]; grind

theorem factors_prod : ∀ (xs ys : List Ex),
    (((xs.zip ys).map fun (x, y) => (([x, y] : List Ex), one)).foldr
        (fun f acc => val d w ps f * acc) 1) =
      eqProd (T d one) (xs.map (V d w ps)) (ys.map (V d w ps))
  | [], _ => by simp [eqProd]
  | _ :: _, [] => by simp [eqProd]
  | x :: xs, y :: ys => by
    simp only [List.zip_cons_cons, List.map_cons, List.foldr_cons, eqProd]
    rw [factors_prod xs ys, val_cons, val_cons]
    simp only [val]; grind

/-! ## One layer -/

theorem getD_map {α : Type} (f : α → F) (l : List α) (a : α) (i : Nat) (hi : i < l.length) :
    f (l.getD i a) = (l.map f).getD i 0 := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem layer_spec (hd : d.Lawful) (p : Profile) (l : Nat) (r : List Ex) (carried : Ex) (n : Nat)
    (hq : 1 ≤ p.q l) (hr : r.length = p.d)
    (h : AllHold (d := d) (w := w) (ps := ps) (layerRows p l r carried n)) :
    let b := layerBase p l
    pv d w ps b = V d w ps carried ∧
    pv d w ps (b + 1) = layerClaim (T d (tw0 p l)) (T d (tw1 p l)) (T d one)
      (fun u => T d ((basis0 p l).getD u {})) (fun u => T d ((basis1 p l).getD u {}))
      (r.map (V d w ps)) ((rhoOf p l).map (V d w ps))
      (pv d w ps (b + 2)) (pv d w ps (b + 3)) (pv d w ps (b + 4)) (pv d w ps (b + 5)) ∧
    X d w (carriedSlot p l n) =
      fold4 (pv d w ps (b + 6)) (pv d w ps (b + 7)) (pv d w ps (b + 2)) (pv d w ps (b + 3))
        (pv d w ps (b + 4)) (pv d w ps (b + 5)) := by
  intro b
  have hqd : p.q l + 2 ≤ p.d := by simp only [Profile.q] at hq ⊢; omega
  simp only [layerRows, AllHold, List.mem_append, List.mem_singleton] at h
  -- the first check: the initial claim is the carried one
  have h0 := check_spec hd _ _ _ (h _ (Or.inl (Or.inl (Or.inl rfl))))
  rw [val_nil hd, val_two hd] at h0
  have hE := prod_spec hd _ _ _ (fun r hr => h r (Or.inl (Or.inl (Or.inr hr))))
  have hAB := ab_spec hd _ _ _ _ _ _ _ (fun r hr => h r (Or.inl (Or.inr hr)))
  have hT : AllHold (d := d) (w := w) (ps := ps) (tailRows p l r (eqPart p l r n).2
      (abPart p l r n).2.1 (abPart p l r n).2.2 (kSlot p l n)) := fun r hr => h r (Or.inr hr)
  -- the product
  have hlen : (eqFactors p l r).length = p.q l := by
    simp [eqFactors, rhoOf, hr]; omega
  have hEv : val d w ps (eqPart p l r n).2 = eqProd (T d one)
      (((r.map (V d w ps)).drop 2).take ((rhoOf p l).map (V d w ps)).length) ((rhoOf p l).map (V d w ps)) := by
    simp only [eqPart] at hE ⊢
    rw [hE, foldl_mul]
    obtain ⟨f0, rest, hfs⟩ : ∃ f0 rest, eqFactors p l r = f0 :: rest := by
      cases hc : eqFactors p l r with
      | nil => rw [hc] at hlen; simp at hlen; omega
      | cons f0 rest => exact ⟨f0, rest, rfl⟩
    have hp := factors_prod (d := d) (w := w) (ps := ps) ((r.drop 2).take (p.q l)) (rhoOf p l)
    simp only [eqFactors] at hfs
    rw [hfs] at hp
    rw [show (eqFactors p l r) = f0 :: rest from by simp only [eqFactors]; exact hfs]
    simp only [List.headD_cons, List.tail_cons]
    simp only [List.foldr_cons] at hp
    rw [← List.map_drop, ← List.map_take, List.length_map, show (rhoOf p l).length = p.q l by simp [rhoOf]]
    rw [← hp]
  -- the interpolation chains
  obtain ⟨hA, hB⟩ := hAB
  simp only [abPart] at hA hB hT
  have hb2 := ab_b_const (basis0 p l) (basis1 p l) ((rhoOf p l).tail) ((rhoOf p l).head (by
      simp [rhoOf]; omega)) 0 ([r.getD 0 0], tw0 p l) (cst (tw1 p l)) (n + (p.q l - 1))
  rw [List.cons_head_tail] at hb2
  generalize abChain (basis0 p l) (basis1 p l) 0 (rhoOf p l) ([r.getD 0 0], tw0 p l) (cst (tw1 p l))
    (n + (p.q l - 1)) = ab at hA hB hT hb2
  obtain ⟨abRows, aL, bL⟩ := ab
  obtain ⟨bts, bc⟩ := bL
  simp only at hA hB hT hb2
  subst hb2
  rw [val_cons, show val d w ps ([], tw0 p l) = T d (tw0 p l) from rfl] at hA
  rw [val_cst] at hB
  -- the rows after the chains
  generalize hk : kSlot p l n = k at hT
  simp only [tailRows, AllHold, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq] at hT
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := hT
  have g0 := gate_spec hd _ _ _ _ t0
  have g1 := gate_spec hd _ _ _ _ t1
  have g2 := gate_spec hd _ _ _ _ t2
  have g3 := gate_spec hd _ _ _ _ t3
  have g4 := gate_spec hd _ _ _ _ t4
  have g5 := gate_spec hd _ _ _ _ t5
  have c6 := check_spec hd _ _ _ t6
  have g7 := gate_spec hd _ _ _ _ t7
  have g8 := gate_spec hd _ _ _ _ t8
  have g9 := gate_spec hd _ _ _ _ t9
  have hx : Limbs.xor {} one = one := by decide
  simp only [hx, val_append1, val_one hd, val_two hd, val_cst, val_nil hd] at g0 g1 g2 g3 g4 g5 c6 g7 g8 g9
  have ek : ∀ i, V d w ps (.lit i) = X d w i := fun _ => rfl
  have ep : ∀ i, V d w ps (P i) = pv d w ps i := fun _ => rfl
  simp only [ek, vOf, betaOf, ep] at g0 g1 g2 g3 g4 g5 c6 g7 g8 g9
  have hbv : val d w ps (bts, one) = val d w ps (bts, {}) + T d one := by
    rw [val_split, val_split, T_zero hd]; grind
  rw [hbv] at g2
  have r0e := getD_map (V d w ps) r 0 0 (by omega)
  have r1e := getD_map (V d w ps) r 0 1 (by omega)
  refine ⟨eq_of_add hd (by rw [ep] at h0; grind), ?_, ?_⟩
  · have := eq_of_add hd c6
    rw [this, hEv]
    simp only [layerClaim]
    rw [← r0e, ← r1e, ← hA, ← hB]
    rw [g5, g4, g3, g2, g1, g0]
    grind
  · simp only [carriedSlot, fold4]
    rw [hk, g9, g8, g7]
    grind

/-! ## All layers and the outputs -/

theorem walk_spec (hd : d.Lawful) (p : Profile) : ∀ (fuel l : Nat) (r : List Ex) (carried : Ex) (n : Nat),
    (∀ l', l ≤ l' → l' < l + fuel → 1 ≤ p.q l') → r.length = p.d →
    AllHold (d := d) (w := w) (ps := ps) (walk p l fuel r carried n) →
    Walk d w ps p l fuel (r.map (V d w ps)) (V d w ps carried)
  | 0, l, r, carried, n, _, hr, h => by
    have ep : ∀ i, V d w ps (P i) = pv d w ps i := fun _ => rfl
    simp only [walk, outRows, AllHold, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
      at h
    have h0 := check_spec hd _ _ _ (h _ (Or.inl (Or.inl (Or.inl rfl))))
    have h1 := gate_spec hd _ _ _ _ (h _ (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
    have h2 := gate_spec hd _ _ _ _ (h _ (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))
    simp only [val_nil hd, val_one hd, val_two hd, ep] at h0 h1 h2
    simp only [Walk]
    refine ⟨eq_of_add hd (by grind), by grind, by grind, ?_, ?_⟩
    · intro i hi
      have hi' := gate_spec hd _ _ _ _ (h _ (Or.inl (Or.inr (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))
      simp only [val_nil hd, val_one hd, ep] at hi'
      grind
    · intro i hi
      have hil : i < (r.reverse.take p.finalVars).length := by
        simp only [List.length_take, List.length_reverse, hr, Profile.d]; omega
      have hmem : ((r.reverse.take p.finalVars)[i], i) ∈ (r.reverse.take p.finalVars).zipIdx :=
        List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hil)
      have hi' := gate_spec hd _ _ _ _ (h _ (Or.inr (List.mem_map.2 ⟨_, hmem, rfl⟩)))
      simp only [val_nil hd, val_one hd] at hi'
      rw [hi']
      have hir : i < r.reverse.length := by simp only [List.length_reverse, hr, Profile.d]; omega
      rw [List.getD_eq_getElem?_getD, ← List.map_reverse, List.getElem?_map, List.getElem?_eq_getElem hir]
      simp only [Option.map_some, Option.getD_some, List.getElem_take]; grind
  | fuel + 1, l, r, carried, n, hq, hr, h => by
    simp only [walk, AllHold, List.mem_append] at h
    have hql := hq l (Nat.le_refl l) (by omega)
    obtain ⟨e1, e2, e3⟩ := layer_spec hd p l r carried n hql hr (fun x hx => h x (Or.inl hx))
    have hqd : p.q l + 2 ≤ p.d := by simp only [Profile.q] at hql ⊢; omega
    have hlen : (nextR p l r).length = p.d := by
      simp [nextR, rhoOf, hr]; omega
    have ih := walk_spec hd p fuel (l + 1) (nextR p l r) (.lit (carriedSlot p l n))
      (carriedSlot p l n + 1) (fun l' h1 h2 => hq l' (by omega) (by omega)) hlen
      (fun x hx => h x (Or.inr hx))
    have hrho : (rhoOf p l).map (V d w ps) =
        (List.range (p.q l)).map fun j => pv d w ps (layerBase p l + 8 + j) := by
      simp only [rhoOf, List.map_map]; rfl
    have hnext : (nextR p l r).map (V d w ps) =
        (List.range (p.q l)).map (fun j => pv d w ps (layerBase p l + 8 + j)) ++
          [pv d w ps (layerBase p l + 6 + 0), pv d w ps (layerBase p l + 6 + 1)] ++
          (r.map (V d w ps)).drop (p.q l + 2) := by
      simp only [nextR, List.map_append, hrho, List.map_drop]; rfl
    have hc : V d w ps (.lit (carriedSlot p l n)) = X d w (carriedSlot p l n) := rfl
    rw [hnext, hc, e3] at ih
    simp only [Walk]
    refine ⟨e1, ?_, ?_⟩
    · rw [e2, hrho]
    · simpa using ih

/-! ## The piece -/

theorem ofList_eval {α β : Type} (inst : List Nat → List Nat → α → β) (env : List Nat) :
    ∀ xs : List α, (ofList xs).eval inst ps env = xs.map (inst ps env)
  | [] => rfl
  | x :: xs => by simp only [ofList, Many.eval, List.map_cons, ofList_eval inst env xs]; rfl

theorem selects_eval (p : Profile) (hp : p ∈ profiles) (hps : ps.take 5 = p.header) :
    (selects p).eval ps [] ≠ 0 := by
  have g : ∀ i, i < 5 → ps.getD i 0 = p.header.getD i 0 := by
    intro i hi; rw [← hps]; simp [List.getD_eq_getElem?_getD, hi]
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega)
  have g3 := g 3 (by omega); have g4 := g 4 (by omega)
  simp only [profiles, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp_all [selects, Profile.header, eqE, Ex.eval, P]

theorem mem_template (p : Profile) (hsel : (selects p).eval ps [] ≠ 0) : ∀ L : List Profile, p ∈ L →
    Item.region ((region p).inst ps []) ∈
      (L.foldr (fun p t => Many.app (.when (selects p) (.one (.region (region p)))) t)
        (.nil : Tmpl)).eval TItem.inst ps []
  | [], h => absurd h List.not_mem_nil
  | q :: L, h => by
    simp only [List.foldr_cons, Many.eval, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h'
    · left; simp [hsel, TItem.inst]
    · right; exact mem_template p hsel L h'

/-- **The FFT-GKR finals.** On every table satisfying `Fft.template` at
    parameter words `ps` whose first five words name a profile `p` of
    `Fft.profiles`, the values the parameter words point at pass, layer by
    layer from the codeword claim at `r0`, the final checks of
    `Radix4FftGkrSpec::verify` with the profile's coset twiddles, and the
    output slots hold the codeword claim, the coefficient claim, `r0` and the
    coefficient point. `hd` is discharged per reading (`CyclePieces`
    instantiates it for `BinExt320`); `hp` and `hps` are what `standard_fft.rs`
    passes, and a parameter list naming no profile installs no rows, which
    `standard_fft.rs` rejects. -/
theorem accepts (hd : d.Lawful) (p : Profile) (hp : p ∈ profiles) (seg : Nat → Seg) (hw : seg 0 = w)
    (hps : ps.take 5 = p.header) (h : (Fft.template.piece ps).Holds d seg) :
    Walk d w ps p 0 p.layers ((List.range p.d).map fun i => pv d w ps (7 + i)) (pv d w ps 5) := by
  have hsel := selects_eval p hp hps
  have hreg : (region p).inst ps [] ∈ (Fft.template.piece ps).regions := by
    simp only [Piece.regions, Tmpl.piece]
    exact List.mem_filterMap.2 ⟨_, mem_template p hsel profiles hp, rfl⟩
  have hr := h.1 _ hreg
  simp only [region, TRegion.inst, Ex.eval, hw, ofList_eval] at hr
  have rows : AllHold (d := d) (w := w) (ps := ps) (rows p) := fun x hx =>
    hr.1 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  have hq : ∀ l, 0 ≤ l → l < 0 + p.layers → 1 ≤ p.q l := by
    simp only [profiles, List.mem_cons, List.mem_nil_iff, or_false] at hp
    intro l _ hl
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [Profile.layers, Profile.q, Profile.d] at hl ⊢ <;> omega
  have hlen : (r0Of p).length = p.d := by simp [r0Of]
  have := walk_spec hd p p.layers 0 (r0Of p) (P 5) scratch hq hlen rows
  have e : (r0Of p).map (V d w ps) = (List.range p.d).map fun i => pv d w ps (7 + i) := by
    simp only [r0Of, List.map_map]; rfl
  rw [e] at this
  exact this

end Dsig.Sheetpan.FftSound
