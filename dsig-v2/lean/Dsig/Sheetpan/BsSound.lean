import Dsig.Sheetpan.Bs
import Dsig.Sheetpan.GatesSound

/-!
# `Dsig.Sheetpan.BsSound`: what the BinExtShout finals compute

`finals`: on every table satisfying `Bs.template` at parameter words `ps`,
the cells the parameters point at satisfy the three final checks of the
SFR2 BinExtShout reductions and the indicator target slot holds the
`gamma`-combination of the finals, as the module doc of `Dsig.Sheetpan.Bs`
writes them. The subject is the template `dsig-sheetpan` loads, for all
parameter words.
-/

namespace Dsig.Sheetpan.BsSound

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Gates Dsig.Sheetpan.GatesSound
  Dsig.Sheetpan.Bs

set_option autoImplicit false

/-- `lookup.rs` `one_hot_poly` at the six finals `v` and `beta`, with `o` one. -/
def hotPoly {F : Type} [CommRing F] (o β : F) (v : Nat → F) : F :=
  let e1 := v 0 + v 1 + v 2 + v 3 + o
  let e2 := v 0 * (v 1 + v 2 + v 3) + v 1 * (v 2 + v 3) + v 2 * v 3
  let bit0 := v 4 + v 1 + v 3
  let bit1 := v 5 + v 2 + v 3
  e1 + β * (e2 + β * (bit0 + β * bit1))

variable {F : Type} [CommRing F] {d : Decode F} {w : Seg} {ps : List Nat}

/-- **The BinExtShout finals.** On every table satisfying `Bs.template` at
    parameter words `ps`: `k_final = t_val * e_val`;
    `prod_final = eq(tau_i, r_i) * Π prod_finals`;
    `oh_final = (eq(tau_m, z_m) + Π (tau_m ++ z_m)) * eq(tau_i2, z_i) * hot`;
    and the indicator target slot holds `Σ_k gamma^k x_k` over
    `x = prod_finals ++ oh_finals`. `hd` is discharged per reading
    (`CyclePieces` instantiates it for `BinExt320`). -/
theorem finals (hd : d.Lawful) (seg : Nat → Seg) (hw : seg 0 = w)
    (h : (Bs.template.piece ps).Holds d seg) :
    let v := V d w ps
    pv d w ps 2 = pv d w ps 0 * pv d w ps 1 ∧
    pv d w ps 3 = eqProd (T d one) (tauI.map v) (rI.map v) * listProd (prodFinals.map v) ∧
    pv d w ps 4 = (eqProd (T d one) (tauM.map v) (zM.map v) + listProd ((tauM ++ zM).map v)) *
      eqProd (T d one) (tauI2.map v) (zI.map v) * hotPoly (T d one) (pv d w ps 5) (fun i => pv d w ps (14 + i)) ∧
    X d w indTarget = hornerEval (pv d w ps 6) ((prodFinals ++ ohFinals).map v) := by
  intro v
  have hr : (region.inst ps []).Holds d w := by
    have := h.1 (region.inst ps []) (by simp [Tmpl.piece, Bs.template, Many.eval, TItem.inst, Piece.regions])
    simp only [region, TRegion.inst, Ex.eval] at this
    rw [hw] at this; exact this
  have rows : AllHold (d := d) (w := w) (ps := ps) Bs.rows := by
    intro x hx
    have := hr.1
    simp only [region, TRegion.inst, ofList_eval] at this
    exact this _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  have mem : ∀ r, r ∈ Bs.rows → (r.inst ps []).Holds d 9 w := rows
  have part : ∀ rs : List TRow, (∀ r ∈ rs, r ∈ Bs.rows) → AllHold (d := d) (w := w) (ps := ps) rs :=
    fun _ hs r hr => mem r (hs r hr)
  have c0 := mem (check (sl [tVal]) (sl [eVal]) (sl [kFinal])) (by simp [Bs.rows])
  have c1 := mem (check valEq.2 products.2 (sl [prodFinal])) (by simp [Bs.rows])
  have c2 := mem (check (sl [.lit mask]) hot (sl [ohFinal])) (by simp [Bs.rows])
  have gMask := mem (gate (all.2.1 ++ absent.2.1, Limbs.xor all.2.2 absent.2.2) rowsEq.2 (sl []) mask) (by simp [Bs.rows])
  have gT := mem (gate (sl [gamma]) ind.2 (sl [prodFinals.headD 0]) indTarget) (by simp [Bs.rows])
  have hVal := part valEq.1 (by simp [Bs.rows]; intros; simp_all)
  have hProd := part products.1 (by simp [Bs.rows]; intros; simp_all)
  have hAll := part all.1 (by simp [Bs.rows]; intros; simp_all)
  have hAbs := part absent.1 (by simp [Bs.rows]; intros; simp_all)
  have hRows := part rowsEq.1 (by simp [Bs.rows]; intros; simp_all)
  have hHot := part hotRows (by simp [Bs.rows]; intros; simp_all)
  have hInd := part ind.1 (by simp [Bs.rows]; intros; simp_all)
  have ek : ∀ i, V d w ps (.lit i) = X d w i := fun _ => rfl
  have ep : ∀ i, V d w ps (P i) = pv d w ps i := fun _ => rfl
  -- the products
  have qVal := eqRows_spec hd tauI rI base (by decide) hVal
  have eAll := eqRows_spec hd tauM zM (base + 15) (by decide) hAll
  have eRows := eqRows_spec hd tauI2 zI (base + 22) (by decide) hRows
  have eProd : val d w ps products.2 = listProd (prodFinals.map v) := by
    have := prodRows_spec hd (P 7) ((List.range 6).map fun i => P (8 + i)) (base + 9) hProd
    exact this
  have eAbs : val d w ps absent.2 = listProd ((tauM ++ zM).map v) := by
    have := prodRows_spec hd (P 40) ([P 41, P 42] ++ zM) (base + 17) hAbs
    exact this
  have names : ∀ i, V d w ps (oh i) = pv d w ps (14 + i) := fun _ => rfl
  simp only [tVal, Bs.eVal, kFinal, prodFinal, ohFinal, gamma] at c0 c1 c2 gT
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := check_spec hd _ _ _ c0
    simp only [val_one hd, ep] at this
    exact eq_of_add hd this
  · have := check_spec hd _ _ _ c1
    simp only [val_one hd, ep] at this
    rw [← qVal, ← eProd]
    exact eq_of_add hd (by simpa [valEq] using this)
  · have hA : all.2 = sl [.lit (base + 16)] := rfl
    have hB : absent.2 = sl [.lit (base + 21)] := rfl
    have hC : rowsEq.2 = sl [.lit (base + 30)] := rfl
    rw [show (eqRows tauM zM (base + 15)).2 = sl [.lit (base + 16)] from rfl, val_one hd, ek] at eAll
    rw [hB, val_one hd, ek] at eAbs
    rw [show (eqRows tauI2 zI (base + 22)).2 = sl [.lit (base + 30)] from rfl, val_one hd, ek] at eRows
    have hx : Limbs.xor ({} : Limbs) {} = {} := by decide
    rw [hA, hB, hC] at gMask
    have gm := gate_spec hd _ _ _ _ gMask
    simp only [sl, List.cons_append, List.nil_append, hx] at gm
    simp only [val, List.foldr_cons, List.foldr_nil, T_zero hd, ek] at gm
    have ch := check_spec hd _ _ _ c2
    simp only [val_one hd, ek, ep] at ch
    simp only [hotRows, AllHold, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq] at hHot
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hHot
    have g1 := gate_spec hd _ _ _ _ h1
    have g2 := gate_spec hd _ _ _ _ h2
    have g3 := gate_spec hd _ _ _ _ h3
    have g4 := gate_spec hd _ _ _ _ h4
    have g5 := gate_spec hd _ _ _ _ h5
    have g6 := gate_spec hd _ _ _ _ h6
    simp only [sl, val, List.foldr_cons, List.foldr_nil, T_zero hd, names, ek, Bs.beta, ep]
      at g1 g2 g3 g4 g5 g6
    simp only [hot, val, List.foldr_cons, List.foldr_nil, names, ek] at ch
    rw [← eAll, ← eAbs, ← eRows]
    have e4 := eq_of_add hd ch
    rw [e4, gm]
    simp only [hotPoly]
    rw [g6, g5, g4, g3, g2, g1]
    grind
  · have hI := horner_spec hd gamma _ _ _ hInd
    have hl : ind.2 = (horner gamma ((prodFinals.tail ++ ohFinals.take 5).reverse) (sl [oh 5]) (base + 38)).2 := rfl
    have g := gate_spec hd _ _ _ _ gT
    rw [val_one hd, val_one hd] at g
    rw [g, show ind.2 = _ from hl, hI, val_one hd]
    rw [← List.foldl_map (f := V d w ps) (g := fun a x => V d w ps gamma * a + x), List.map_reverse,
      ← hornerEval_append]
    have hlist : prodFinals ++ ohFinals = prodFinals.headD 0 :: ((prodFinals.tail ++ ohFinals.take 5) ++ [oh 5]) := rfl
    rw [hlist]
    simp only [List.map_cons, List.map_append, hornerEval, gamma, ep]
    grind

end Dsig.Sheetpan.BsSound
