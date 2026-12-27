import Dsig.Sheetpan.Fft
import Dsig.Sheetpan.GatesSound
import Dsig.Spine.Radix4FftGkr
import Dsig.Sheetpan.ChainSound

/-!
# `Dsig.Sheetpan.FftSound`: what the FFT-GKR finals compute

`accepts`: on every table satisfying `Fft.template` at parameter words `ps`
that name one of `Fft.profiles`, the values the parameter words point at
pass the final checks of `Radix4FftGkrSpec::verify` (`fft_gkr.rs`), layer
by layer from the codeword claim at `r0` (`Walk`), and the output slots hold
the codeword claim, the coefficient claim, `r0` and the coefficient point.
The subject is the template `dsig-sheetpan` loads, for all parameter words;
the twiddles are those `Fft` computes with `BinPcsVerify.twBases`.

`verifies`: the same tables finish the transparent verifier itself
(`Dsig.Spine.Radix4FftGkr.verify`, the model of `verify_in` shared with
the transparent children). For every proof and challenge stream recorded
where the parameter words point (`Recorded`: the round challenges, betas
and finals), with each layer's final claim its rounds' reduction of its
initial claim (`Chains`), the verifier accepts and returns the obligation the output
slots hold. `layerRhs_eq` and `foldFinals_eq` are the step: the verifier's
check and fold are `layerClaim` and `fold4` in characteristic two.
-/

namespace Dsig.Sheetpan.FftSound

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Gates Dsig.Sheetpan.GatesSound Dsig.Sheetpan.Fft
open Dsig.Spine.Radix4FftGkr (interp)

set_option autoImplicit false

/-! ## The checks of `Radix4FftGkrSpec::verify`, over any ring -/

section spec
variable {F : Type} [CommRing F]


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

/-! ## The product and the interpolation chains -/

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

/-! ## One layer -/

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
  have hlen : (layerFactors p l r).length = p.q l := by
    simp [layerFactors, eqFactors, rhoOf, hr]; omega
  have hEv : val d w ps (eqPart p l r n).2 = eqProd (T d one)
      (((r.map (V d w ps)).drop 2).take ((rhoOf p l).map (V d w ps)).length) ((rhoOf p l).map (V d w ps)) := by
    simp only [eqPart] at hE ⊢
    rw [hE, foldl_mul]
    obtain ⟨f0, rest, hfs⟩ : ∃ f0 rest, layerFactors p l r = f0 :: rest := by
      cases hc : layerFactors p l r with
      | nil => rw [hc] at hlen; simp at hlen; omega
      | cons f0 rest => exact ⟨f0, rest, rfl⟩
    have hp := factors_prod (d := d) (w := w) (ps := ps) ((r.drop 2).take (p.q l)) (rhoOf p l)
    rw [show eqFactors ((r.drop 2).take (p.q l)) (rhoOf p l) = f0 :: rest from hfs] at hp
    rw [hfs]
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

/-! ## The verifier the rows finish: `Radix4FftGkr.verify` -/

/-- The verifier's spec for profile `p` with `bv` block variables. -/
def specOf (p : Profile) (bv : Nat) : Spine.Radix4FftGkr.Spec :=
  ⟨p.d0, p.totalFolds, p.finalVars, p.logInvRate, bv⟩

variable (d) in
/-- `BinExt::from_gf64` under the reading: a twiddle as the rows write it. -/
def emb (x : Dsig.BinField.GF2_64) : F := T d (gfL x)

theorem getD_emb (hd : d.Lawful) (xs : List Dsig.BinField.GF2_64) (u : Nat) :
    (xs.map (emb d)).getD u 0 = T d ((xs.map gfL).getD u {}) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[u]? <;> simp [emb, T_zero hd]

/-- The verifier's right side of a layer check is `layerClaim`. -/
theorem layerRhs_eq (hd : d.Lawful) (ho : T d one = 1) (p : Profile) (l : Nat) (r rho : List F)
    (v0 v1 v2 v3 : F) :
    Spine.Radix4FftGkr.layerRhs (emb d) (subs p) (step p l) (r.getD 0 0) (r.getD 1 0)
        ((r.drop 2).take rho.length) rho (v0, v1, v2, v3) =
      layerClaim (T d (tw0 p l)) (T d (tw1 p l)) (T d one)
        (fun u => T d ((basis0 p l).getD u {})) (fun u => T d ((basis1 p l).getD u {})) r rho v0 v1 v2 v3 := by
  simp only [Spine.Radix4FftGkr.layerRhs, layerClaim, basis0, basis1, Spine.Radix4FftGkr.stepBasis,
    getD_emb hd, eqEval_eq hd.char2, ho, tw0, tw1, emb]
  grind

theorem foldFinals_eq (b0 b1 v0 v1 v2 v3 : F) :
    Spine.Radix4FftGkr.foldFinals b0 b1 (v0, v1, v2, v3) = fold4 b0 b1 v0 v1 v2 v3 := by
  simp only [Spine.Radix4FftGkr.foldFinals, fold4]; grind

variable (d w ps) in
/-- The transcript of layers `l, l + 1, …` of a proof, recorded where the
    parameter words point: the layer has its `q` rounds, its round
    challenges are the draws from `pos` on and its betas the two after
    them, and its finals are the four values. -/
def Recorded (p : Profile) (ch : Nat → F) : Nat → Nat → List (Spine.Radix4FftGkr.Layer F) → Prop
  | _, _, [] => True
  | l, pos, lp :: rest =>
    let b := layerBase p l
    lp.rounds.length = p.q l ∧
    (∀ j, j < p.q l → pv d w ps (b + 8 + j) = ch (pos + j)) ∧
    pv d w ps (b + 6) = ch (pos + p.q l) ∧ pv d w ps (b + 7) = ch (pos + p.q l + 1) ∧
    lp.finals = (pv d w ps (b + 2), pv d w ps (b + 3), pv d w ps (b + 4), pv d w ps (b + 5)) ∧
    Recorded p ch (l + 1) (pos + p.q l + 2) rest

variable (d w ps) in
/-- Each layer's final claim is its rounds' reduction of its initial claim,
    at its round challenges (the draws from `pos` on). -/
def Chains (p : Profile) (ch : Nat → F) : Nat → Nat → List (Spine.Radix4FftGkr.Layer F) → Prop
  | _, _, [] => True
  | l, pos, lp :: rest =>
    pv d w ps (layerBase p l + 1) = Spine.Radix4FftGkr.chain (pv d w ps (layerBase p l)) lp.rounds
      ((List.range (p.q l)).map fun j => ch (pos + j)) ∧
    Chains p ch (l + 1) (pos + p.q l + 2) rest

variable [DecidableEq F]

theorem verifyLayers_of_walk (hd : d.Lawful) (ho : T d one = 1) (p : Profile) (bv : Nat) (ch : Nat → F) :
    ∀ (layers : List (Spine.Radix4FftGkr.Layer F)) (l pos : Nat) (r : List F) (carried : F),
    (∀ l', l ≤ l' → l' < l + layers.length → 1 ≤ p.q l') → r.length = p.d →
    Recorded d w ps p ch l pos layers → Chains d w ps p ch l pos layers → Walk d w ps p l layers.length r carried →
    ∃ r' v', Spine.Radix4FftGkr.verifyLayers (emb d) (specOf p bv) ch l pos r carried layers = some (r', v') ∧
      r'.length = p.d ∧ Walk d w ps p (l + layers.length) 0 r' v'
  | [], l, _, r, carried, _, hr, _, _, hw => ⟨r, carried, rfl, hr, by simpa [Walk] using hw⟩
  | lp :: rest, l, pos, r, carried, hq, hr, hrec, hchs, hw => by
    have hql := hq l (Nat.le_refl l) (by simp)
    have hqd : p.q l + 2 ≤ p.d := by simp only [Profile.q] at hql ⊢; omega
    simp only [Recorded] at hrec
    obtain ⟨hn, hrho, hb0, hb1, hfin, hrest⟩ := hrec
    simp only [Chains] at hchs
    obtain ⟨hch, hchs⟩ := hchs
    simp only [List.length_cons, Walk] at hw
    obtain ⟨w0, w1, w2⟩ := hw
    have erho : ((List.range (p.q l)).map fun j => pv d w ps (layerBase p l + 8 + j)) =
        (List.range (p.q l)).map fun j => ch (pos + j) :=
      List.map_congr_left fun j hj => hrho j (List.mem_range.1 hj)
    rw [erho] at w1 w2
    have hlen : ((List.range (p.q l)).map fun j => ch (pos + j)).length = p.q l := by simp
    have hrhs := layerRhs_eq hd ho p l r ((List.range (p.q l)).map fun j => ch (pos + j))
      (pv d w ps (layerBase p l + 2)) (pv d w ps (layerBase p l + 3))
      (pv d w ps (layerBase p l + 4)) (pv d w ps (layerBase p l + 5))
    rw [hlen] at hrhs
    have hcheck : Spine.Radix4FftGkr.chain carried lp.rounds ((List.range (p.q l)).map fun j => ch (pos + j)) +
        Spine.Radix4FftGkr.layerRhs (emb d) (subs p) (step p l) (r.getD 0 0) (r.getD 1 0)
          ((r.drop 2).take (p.q l)) ((List.range (p.q l)).map fun j => ch (pos + j)) lp.finals = 0 := by
      rw [hfin, hrhs, ← w0, ← hch, ← w1]
      exact hd.char2 _
    have hnext : ((List.range (p.q l)).map fun j => ch (pos + j)) ++ [ch (pos + p.q l), ch (pos + p.q l + 1)] ++
        r.drop (2 + p.q l) = ((List.range (p.q l)).map fun j => ch (pos + j)) ++
          [pv d w ps (layerBase p l + 6 + 0), pv d w ps (layerBase p l + 6 + 1)] ++ r.drop (p.q l + 2) := by
      rw [Nat.add_comm 2 (p.q l)]; simp [hb0, hb1]
    have hlen' : (((List.range (p.q l)).map fun j => ch (pos + j)) ++ [ch (pos + p.q l), ch (pos + p.q l + 1)] ++
        r.drop (2 + p.q l)).length = p.d := by simp [hr]; omega
    have hfold : Spine.Radix4FftGkr.foldFinals (ch (pos + p.q l)) (ch (pos + p.q l + 1)) lp.finals =
        fold4 (pv d w ps (layerBase p l + 6 + 0)) (pv d w ps (layerBase p l + 6 + 1))
          (pv d w ps (layerBase p l + 2 + 0)) (pv d w ps (layerBase p l + 2 + 1))
          (pv d w ps (layerBase p l + 2 + 2)) (pv d w ps (layerBase p l + 2 + 3)) := by
      rw [hfin, foldFinals_eq, ← hb0, ← hb1]
    obtain ⟨r', v', e1, e2, e3⟩ := verifyLayers_of_walk hd ho p bv ch rest (l + 1) (pos + p.q l + 2)
      (((List.range (p.q l)).map fun j => ch (pos + j)) ++ [ch (pos + p.q l), ch (pos + p.q l + 1)] ++
        r.drop (2 + p.q l)) (Spine.Radix4FftGkr.foldFinals (ch (pos + p.q l)) (ch (pos + p.q l + 1)) lp.finals)
      (fun l' h1 h2 => hq l' (by omega) (by simp at h2 ⊢; omega)) hlen' hrest hchs
      (by rw [hnext, hfold]; exact w2)
    refine ⟨r', v', ?_, e2, by simpa [Nat.add_assoc, Nat.add_comm 1] using e3⟩
    simp only [Spine.Radix4FftGkr.verifyLayers]
    have eq : (specOf p bv).q l = p.q l := rfl
    have es : (specOf p bv).subs = subs p := rfl
    have et : (specOf p bv).totalFolds + 2 * l = step p l := rfl
    rw [eq, es, et, hn]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, hcheck]
    exact e1

/-- **The FFT-GKR finals finish `Radix4FftGkrSpec::verify`.** On every
    table satisfying `Fft.template` at parameter words `ps` naming a profile
    `p` of `Fft.profiles`, for every proof `pf` and challenge stream `ch`
    whose transcript the parameter words point at, the transparent verifier
    (`Radix4FftGkr.verify`, at `p` with any `bv` block variables) accepts,
    and the obligation it returns is what the output slots hold: the
    codeword claim, `r0`, the coefficient point and the coefficient claim.

    Who discharges the hypotheses: `hd` and `ho` per reading
    (`CyclePieces.reading_lawful`, `CyclePieces.gates_one` for
    `BinExt320`); `hp`, `hps` and `hlen` by `standard_fft.rs`, which passes
    the registered profile and rejects others; `hcw`, `hr0` and `hrec` by
    the recorder of `standard_unified.rs` (`Writer::draws`, `message`,
    `rounds`, `scalar`, bound to the duplex by the transcript tape); `hchs`
    by the rows of the layers' round chains (`ChainSound.deg4_chain`). -/
theorem verifies (hd : d.Lawful) (ho : T d one = 1) (p : Profile) (hp : p ∈ profiles) (seg : Nat → Seg)
    (hw : seg 0 = w) (hps : ps.take 5 = p.header) (h : (Fft.template.piece ps).Holds d seg)
    (bv : Nat) (pf : Spine.Radix4FftGkr.Proof F) (ch : Nat → F) (hlen : pf.layers.length = p.layers)
    (hcw : pv d w ps 5 = pf.cwVal) (hr0 : ∀ i, i < p.d → pv d w ps (7 + i) = ch i)
    (hrec : Recorded d w ps p ch 0 (p.d + bv) pf.layers) (hchs : Chains d w ps p ch 0 (p.d + bv) pf.layers) :
    Spine.Radix4FftGkr.verify (emb d) (specOf p bv) ch pf = some
      { r0 := (List.range p.d).map fun i => X d w (r0Out + i),
        rBatch := (List.range bv).map fun k => ch (p.d + k),
        rCoeffs := (List.range p.finalVars).map fun i => X d w (rCoeffsOut + i),
        cwVal := X d w cwOut, coeffsVal := X d w coeffsOut } := by
  have hwalk := accepts hd p hp seg hw hps h
  have er0 : ((List.range p.d).map fun i => pv d w ps (7 + i)) = (List.range p.d).map ch :=
    List.map_congr_left fun i hi => hr0 i (List.mem_range.1 hi)
  rw [er0, hcw, ← hlen] at hwalk
  have hq : ∀ l, 0 ≤ l → l < 0 + pf.layers.length → 1 ≤ p.q l := by
    rw [hlen]
    simp only [profiles, List.mem_cons, List.mem_nil_iff, or_false] at hp
    intro l _ hl
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [Profile.layers, Profile.q, Profile.d] at hl ⊢ <;> omega
  obtain ⟨r', v', e1, e2, e3⟩ := verifyLayers_of_walk hd ho p bv ch pf.layers 0 (p.d + bv) _ _ hq
    (by simp) hrec hchs hwalk
  simp only [Walk] at e3
  obtain ⟨o0, o1, o2, o3, o4⟩ := e3
  have hl : (specOf p bv).layers = p.layers := rfl
  simp only [Spine.Radix4FftGkr.verify, hl, hlen, ne_eq, not_true_eq_false, ↓reduceIte]
  have ed : (specOf p bv).d = p.d := rfl
  have eb : (specOf p bv).batchVars = bv := rfl
  have ef : (specOf p bv).finalVars = p.finalVars := rfl
  rw [ed, eb, ef, e1]
  simp only [Option.some.injEq, Spine.Radix4FftGkr.Obligation.mk.injEq]
  refine ⟨?_, trivial, ?_, by rw [o1, hcw], by rw [o2, ← o0]⟩
  · refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [o3 i hi, hr0 i hi]
  · refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    have hid : i < p.d := by simp only [Profile.d]; omega
    rw [o4 i hi, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
    rw [e2]

/-! ## The round chains: `Chain.deg4` -/

variable (d w ps) in
/-- Where the round chain of layer `l` sits: its rows are `Chain.deg4` at
    `[lv, start l, q l, t3 l]`, the parameter words of the layer's initial
    and final claims point at slot 0 of lanes `start l` and
    `start l + q l`, those of its round challenges at slot 5 of lanes
    `start l + j`, and slots 1–4 of lane `start l + j` hold round `j`'s
    message of `lp`. -/
def Placed (p : Profile) (lv : Nat) (start t3 : Nat → Nat) (l : Nat) (lp : Spine.Radix4FftGkr.Layer F) : Prop :=
  (∀ r ∈ Chain.deg4Rows, (r.inst [lv, start l, p.q l, t3 l] []).Holds d 3 w) ∧
  ps.getD (layerBase p l) 0 = start l * 8 ∧ ps.getD (layerBase p l + 1) 0 = (start l + p.q l) * 8 ∧
  (∀ j, j < p.q l → ps.getD (layerBase p l + 8 + j) 0 = (start l + j) * 8 + 5) ∧
  ChainSound.msgs d w (start l) (p.q l) = lp.rounds

omit [DecidableEq F] in
/-- The rows of the layers' round chains make `Chains`. -/
theorem chains_of_rows (hd : d.Lawful) (p : Profile) (ch : Nat → F) (lv : Nat) (start t3 : Nat → Nat) :
    ∀ (layers : List (Spine.Radix4FftGkr.Layer F)) (l pos : Nat),
    Recorded d w ps p ch l pos layers →
    (∀ i (hi : i < layers.length), Placed d w ps p lv start t3 (l + i) layers[i]) →
    Chains d w ps p ch l pos layers
  | [], _, _, _, _ => trivial
  | lp :: rest, l, pos, hrec, hpl => by
    simp only [Recorded] at hrec
    obtain ⟨_, hrho, _, _, _, hrest⟩ := hrec
    obtain ⟨rows, h0, h1, hj, hm⟩ := hpl 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at rows h0 h1 hj hm
    have hc := ChainSound.deg4_chain hd [lv, start l, p.q l, t3 l] rows
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hc
    refine ⟨?_, chains_of_rows hd p ch lv start t3 rest (l + 1) (pos + p.q l + 2) hrest
      (fun i hi => by
        have := hpl (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rwa [show l + (i + 1) = l + 1 + i by omega] at this)⟩
    have e0 : pv d w ps (layerBase p l) = ChainSound.C d w (start l) 0 := by
      rw [pv, h0, ← ChainSound.X_eq_C (start l) 0, Nat.add_zero]
    have e1 : pv d w ps (layerBase p l + 1) = ChainSound.C d w (start l + p.q l) 0 := by
      rw [pv, h1, ← ChainSound.X_eq_C _ 0, Nat.add_zero]
    have er : ChainSound.rhos d w (start l) (p.q l) = (List.range (p.q l)).map fun j => ch (pos + j) := by
      refine List.map_congr_left fun j hjm => ?_
      have hjl := List.mem_range.1 hjm
      rw [← hrho j hjl, pv, hj j hjl, ChainSound.X_eq_C _ 5]
    rw [e0, e1, hc, hm, er]

/-- **The FFT-GKR finals and round chains accept as `Radix4FftGkrSpec::verify`.**
    `verifies` with its round chains given by rows: on every table
    satisfying `Fft.template` at a profile of `Fft.profiles`, with layer
    `l`'s round chain registered as `Chain.deg4` and placed where the
    parameter words point (`Placed`), and a proof's transcript recorded
    there, the transparent verifier accepts and returns the obligation the
    output slots hold.

    Who discharges the hypotheses: as for `verifies`, and `hpl` by
    `standard_unified.rs`, which appends each layer's chain rows to the
    unified region (`lean_piece::deg4_chain`), points the layer's initial
    and final claims at slot 0 of its first and past-last lane and its
    challenges at slot 5 (`Writer::rounds`), and records the round messages
    in slots 1–4. -/
theorem verifies_rows (hd : d.Lawful) (ho : T d one = 1) (p : Profile) (hp : p ∈ profiles) (seg : Nat → Seg)
    (hw : seg 0 = w) (hps : ps.take 5 = p.header) (h : (Fft.template.piece ps).Holds d seg)
    (bv : Nat) (pf : Spine.Radix4FftGkr.Proof F) (ch : Nat → F) (hlen : pf.layers.length = p.layers)
    (hcw : pv d w ps 5 = pf.cwVal) (hr0 : ∀ i, i < p.d → pv d w ps (7 + i) = ch i)
    (hrec : Recorded d w ps p ch 0 (p.d + bv) pf.layers)
    (lv : Nat) (start t3 : Nat → Nat)
    (hpl : ∀ i (hi : i < pf.layers.length), Placed d w ps p lv start t3 i pf.layers[i]) :
    Spine.Radix4FftGkr.verify (emb d) (specOf p bv) ch pf = some
      { r0 := (List.range p.d).map fun i => X d w (r0Out + i),
        rBatch := (List.range bv).map fun k => ch (p.d + k),
        rCoeffs := (List.range p.finalVars).map fun i => X d w (rCoeffsOut + i),
        cwVal := X d w cwOut, coeffsVal := X d w coeffsOut } :=
  verifies hd ho p hp seg hw hps h bv pf ch hlen hcw hr0 hrec
    (chains_of_rows hd p ch lv start t3 pf.layers 0 (p.d + bv) hrec (fun i hi => by simpa using hpl i hi))


variable (d w ps) in
/-- Replay the layer transcript at the parameter offsets, advancing the
draw cursor by the actual round count and two final challenges. -/
def checkRecording (p : Profile) (ch : Nat → F) : Nat → Nat → List (Spine.Radix4FftGkr.Layer F) → Bool
  | _, _, [] => true
  | l, pos, lp :: rest =>
    let b := layerBase p l
    decide (lp.rounds.length = p.q l) &&
    ((List.range (p.q l)).all fun j => decide (pv d w ps (b + 8 + j) = ch (pos + j))) &&
    decide (pv d w ps (b + 6) = ch (pos + p.q l)) &&
    decide (pv d w ps (b + 7) = ch (pos + p.q l + 1)) &&
    decide (lp.finals = (pv d w ps (b + 2), pv d w ps (b + 3), pv d w ps (b + 4), pv d w ps (b + 5))) &&
    checkRecording p ch (l + 1) (pos + p.q l + 2) rest

theorem recorded_of_check {p : Profile} {ch : Nat → F} {l pos : Nat} {ls : List (Spine.Radix4FftGkr.Layer F)}
    (h : checkRecording d w ps p ch l pos ls = true) : Recorded d w ps p ch l pos ls := by
  induction ls generalizing l pos with
  | nil => trivial
  | cons lp rest ih =>
    simp only [checkRecording, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
      and_assoc] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ih h.2.2.2.2.2⟩

variable (d w ps) in
def checkLayer (p : Profile) (lv : Nat) (start t3 : Nat → Nat) (l : Nat)
    (lp : Spine.Radix4FftGkr.Layer F) : Bool :=
  (Chain.deg4Rows.all fun r => (r.inst [lv, start l, p.q l, t3 l] []).checkTrace d 3 w) &&
  decide (ps.getD (layerBase p l) 0 = start l * 8) &&
  decide (ps.getD (layerBase p l + 1) 0 = (start l + p.q l) * 8) &&
  ((List.range (p.q l)).all fun j => decide (ps.getD (layerBase p l + 8 + j) 0 = (start l + j) * 8 + 5)) &&
  decide (ChainSound.msgs d w (start l) (p.q l) = lp.rounds)

theorem placed_of_check {p : Profile} {lv l : Nat} {start t3 : Nat → Nat} {lp : Spine.Radix4FftGkr.Layer F}
    (h : checkLayer d w ps p lv start t3 l lp = true) : Placed d w ps p lv start t3 l lp := by
  simp only [checkLayer, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, and_assoc] at h
  exact ⟨fun r hr => Row.holds_of_check (h.1 r hr), h.2⟩

theorem verify_checked_trace (hd : d.Lawful) (ho : T d one = 1) (p : Profile) (hp : p ∈ profiles) (seg : Nat → Seg)
    (hw : seg 0 = w) (hps : ps.take 5 = p.header) (h : (Fft.template.piece ps).checkTrace d seg = true)
    (bv : Nat) (pf : Spine.Radix4FftGkr.Proof F) (ch : Nat → F) (hlen : pf.layers.length = p.layers)
    (hcw : pv d w ps 5 = pf.cwVal) (hr0 : ∀ i, i < p.d → pv d w ps (7 + i) = ch i)
    (hrec : checkRecording d w ps p ch 0 (p.d + bv) pf.layers = true)
    (lv : Nat) (start t3 : Nat → Nat)
    (hpl : (List.finRange pf.layers.length).all (fun i =>
      checkLayer d w ps p lv start t3 i.val pf.layers[i.val]) = true) :
    Spine.Radix4FftGkr.verify (emb d) (specOf p bv) ch pf = some
      { r0 := (List.range p.d).map fun i => X d w (r0Out + i),
        rBatch := (List.range bv).map fun k => ch (p.d + k),
        rCoeffs := (List.range p.finalVars).map fun i => X d w (rCoeffsOut + i),
        cwVal := X d w cwOut, coeffsVal := X d w coeffsOut } :=
  verifies_rows hd ho p hp seg hw hps (Piece.holds_of_check h) bv pf ch hlen hcw hr0
    (recorded_of_check hrec) lv start t3 fun i hi =>
      placed_of_check (List.all_eq_true.mp hpl ⟨i, hi⟩ (List.mem_finRange _))

end Dsig.Sheetpan.FftSound
