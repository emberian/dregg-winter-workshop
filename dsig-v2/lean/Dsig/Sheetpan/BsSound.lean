import Dsig.Sheetpan.Bs
import Dsig.Sheetpan.GatesSound
import Dsig.Spine.BinExtShout
import Dsig.Sheetpan.ChainSound

/-!
# `Dsig.Sheetpan.BsSound`: what the BinExtShout finals compute

`finals`: on every table satisfying `Bs.template` at parameter words `ps`,
the cells the parameters point at satisfy the three final checks of the
SFR2 BinExtShout reductions and the indicator target slot holds the
`gamma`-combination of the finals, as the module doc of `Dsig.Sheetpan.Bs`
writes them. The subject is the template `dsig-sheetpan` loads, for all
parameter words.

`verifies`: the same tables finish the verifier itself
(`Dsig.Spine.BinExtShout.verify`, the model of `BinExtShoutSpec::verify`
at `spec`). For every proof and challenge stream recorded where the
parameter words point, with the three round chains reducing to the final
cells, the verifier accepts and returns the obligation those cells hold.
`mDot_eq` is the step that is not a rewrite: the verifier's
`Σ_{m < 7} eq_table(tau_m)[m] eq_table(z_m)[m]` is the rows' equality
polynomial plus the corner product.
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

/-! ## The verifier the rows finish: `BinExtShout.verify` -/

/-- The SFR2 lookup the rows are written for: `2^14` arena entries (seven
    base-4 digits, three digit variables), `2^10` queries. -/
def spec : Spine.BinExtShout.Spec := ⟨14, 10⟩

#guard spec.digits = 7 && spec.digitVars = 3 && spec.gammaAt = 61

section verifier
variable {G : Type} [CommRing G]

theorem gammaSum_eq (g : G) : ∀ (xs : List G) (a p : G),
    (xs.foldl (fun (acc : G × G) x => (acc.1 + acc.2 * x, acc.2 * g)) (a, p)).1 = a + p * hornerEval g xs
  | [], a, p => by simp [hornerEval]; grind
  | x :: xs, a, p => by
    simp only [List.foldl_cons, hornerEval]
    rw [gammaSum_eq g xs]; grind

theorem foldl_mul_eq (xs : List G) : xs.foldl (· * ·) 1 = listProd xs := by
  rw [listProd, List.foldl_eq_foldr_reverse]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil] at ih ⊢
    rw [← ih]
    generalize xs.reverse = ys
    induction ys with
    | nil => simp; grind
    | cons y ys ihy => simp only [List.foldr_cons]; rw [ihy]; grind

/-- `Σ_{m < 7} eq_table(a)[m] · eq_table(b)[m]` over three variables is the
    equality polynomial without the corner `111`; in characteristic two,
    `eqProd 1 a b + Π a Π b`. -/
theorem mDot_eq (h2 : ∀ x : G, x + x = 0) (a0 a1 a2 b0 b1 b2 : G) :
    (List.range 7).foldl (fun acc m => acc + Dsig.Spine.Sumcheck.eqAt [a0, a1, a2] m *
      Dsig.Spine.Sumcheck.eqAt [b0, b1, b2] m) 0 =
      eqProd 1 [a0, a1, a2] [b0, b1, b2] + listProd [a0, a1, a2, b0, b1, b2] := by
  rw [← eqEval_eq h2]
  have hL := h2 (a0 * (a1 * (a2 * (b0 * (b1 * (b2 * 1))))))
  simp [Dsig.Spine.Sumcheck.eqAt, Dsig.Spine.Sumcheck.eqEval, listProd, List.range_succ, List.zipIdx,
    Nat.testBit]
  grind

end verifier

variable [DecidableEq F]

/-- **The BinExtShout finals finish `BinExtShoutSpec::verify`.** On every
    table satisfying `Bs.template` at parameter words `ps`, for every proof
    `pf` and challenge stream `ch` recorded where the parameter words point,
    the verifier `BinExtShout.verify` (at `spec`, any interpolation nodes
    and inverse) accepts and returns the obligation those cells hold, with
    the indicator target in slot `indTarget`.

    Who discharges the hypotheses: `hd` and `ho` per reading
    (`CyclePieces.reading_lawful`, `CyclePieces.gates_one`); the cell
    equations `ht`, `he`, `hpf`, `hoh`, `htauI`, `hrI`, `htauM`, `htauI2`,
    `hz`, `hbeta`, `hgamma` by the recorder of `standard_unified.rs`
    (`Writer::draws`, `message`, `rounds`, `scalar`, bound to the duplex by
    the transcript tape); the three round chains `hk`, `hprod`, `hoh'` by the
    rows `standard_unified.rs` registers for the `K`, `PRODUCT` and `OH` lanes:
    `hk` by `k_of_rows` (`Chain.deg2`), `hoh'` by `oh_of_rows` (`Chain.deg3`),
    `hprod` by `PRODUCT.emit_rows`, still hand-written. -/
theorem verifies (hd : d.Lawful) (ho : T d one = 1) (seg : Nat → Seg) (hw : seg 0 = w)
    (h : (Bs.template.piece ps).Holds d seg) (node : Nat → F) (inv : F → F)
    (pf : Spine.BinExtShout.Proof F) (ch : Nat → F)
    (ht : pf.tVal = pv d w ps 0) (he : pf.eVal = pv d w ps 1)
    (hpf : pf.prodFinals = prodFinals.map (V d w ps)) (hoh : ∀ i : Fin 6, pf.ohFinals i = pv d w ps (14 + i))
    (htauI : tauI.map (V d w ps) = Spine.BinExtShout.draws ch 0 10)
    (hrI : rI.map (V d w ps) = Spine.BinExtShout.draws ch 24 10)
    (htauM : tauM.map (V d w ps) = Spine.BinExtShout.draws ch 34 3)
    (htauI2 : tauI2.map (V d w ps) = Spine.BinExtShout.draws ch 37 10)
    (hz : (zM ++ zI).map (V d w ps) = Spine.BinExtShout.draws ch 48 13)
    (hbeta : pv d w ps 5 = ch 47) (hgamma : pv d w ps 6 = ch 61)
    (hk : (Spine.Sumcheck.verifyQuad pf.read pf.kRounds 14 ch 10).map (·.2) = some (pv d w ps 2))
    (hprod : (Spine.Sumcheck.verifyRounds node inv pf.eVal pf.prodRounds 10 8 ch 24).map (·.2) = some (pv d w ps 3))
    (hoh' : (Spine.Sumcheck.verifyRounds node inv 0 pf.ohRounds 13 3 ch 48).map (·.2) = some (pv d w ps 4)) :
    Spine.BinExtShout.verify node inv spec ch pf = some
      { tauI := tauI.map (V d w ps), rK := Spine.BinExtShout.draws ch 10 14, rI := rI.map (V d w ps),
        zM := zM.map (V d w ps), zI := zI.map (V d w ps), gammaInd := pv d w ps 6, read := pf.read,
        tVal := pv d w ps 0, indTarget := X d w indTarget } := by
  obtain ⟨f0, f1, f2, f3⟩ := finals hd seg hw h
  rw [ho] at f1 f2
  have ek := Spine.Sumcheck.verifyQuad_point hk
  have ep := Spine.Sumcheck.verifyRounds_point node inv hprod
  have eo := Spine.Sumcheck.verifyRounds_point node inv hoh'
  have hlen : pf.prodFinals.length = spec.digits := by
    rw [hpf]; simp [prodFinals, spec, Spine.BinExtShout.Spec.digits]
  simp only [Spine.BinExtShout.verify]
  have s1 : spec.logK = 14 := rfl
  have s2 : spec.logN = 10 := rfl
  have s3 : spec.kAt = 10 := rfl
  have s4 : spec.prodAt = 24 := rfl
  have s5 : spec.digitVars = 3 := by decide
  have s6 : spec.digits = 7 := rfl
  have s7 : spec.tauMAt = 34 := by decide
  have s8 : spec.tauI2At = 37 := by decide
  have s9 : spec.betaAt = 47 := by decide
  have s10 : spec.ohAt = 48 := by decide
  have s11 : spec.gammaAt = 61 := by decide
  simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
  rw [he] at ep
  have ep' : Spine.Sumcheck.verifyRounds node inv (pv d w ps 1) pf.prodRounds 10 8 ch 24 =
      some (rI.map (V d w ps), pv d w ps 3) := by rw [ep, hrI]; rfl
  have hd13 : (List.map (fun i => ch (48 + i)) (List.range 13)) = (zM ++ zI).map (V d w ps) := by rw [hz]; rfl
  have hzM : (List.map (fun i => ch (48 + i)) (List.range 13)).take 3 = zM.map (V d w ps) := by
    rw [hd13, List.map_append, List.take_left' (by simp [zM])]
  have hzI : (List.map (fun i => ch (48 + i)) (List.range 13)).drop 3 = zI.map (V d w ps) := by
    rw [hd13, List.map_append, List.drop_left' (by simp [zM])]
  have eM : tauM.map (V d w ps) = [pv d w ps 40, pv d w ps 41, pv d w ps 42] := rfl
  have eZ : zM.map (V d w ps) = [pv d w ps 53, pv d w ps 54, pv d w ps 55] := rfl
  have c1 : pv d w ps 3 = Spine.Sumcheck.eqEval (Spine.BinExtShout.draws ch 0 10) (rI.map (V d w ps)) *
      List.foldl (fun x1 x2 => x1 * x2) 1 pf.prodFinals := by
    rw [← htauI, eqEval_eq hd.char2, foldl_mul_eq, hpf, f1]
  have hot : Spine.BinExtShout.oneHot pf.ohFinals (ch 47) = hotPoly 1 (pv d w ps 5) (fun i => pv d w ps (14 + i)) := by
    simp only [Spine.BinExtShout.oneHot, hotPoly, hoh, hbeta]; rfl
  have c2 : pv d w ps 4 = List.foldl (fun acc m => acc + Spine.Sumcheck.eqAt (Spine.BinExtShout.draws ch 34 3) m *
        Spine.Sumcheck.eqAt (zM.map (V d w ps)) m) 0 (List.range 7) *
      Spine.Sumcheck.eqEval (Spine.BinExtShout.draws ch 37 10) (zI.map (V d w ps)) *
      Spine.BinExtShout.oneHot pf.ohFinals (ch 47) := by
    rw [← htauM, ← htauI2, eqEval_eq hd.char2, hot, f2, eM, eZ, mDot_eq hd.char2]
    rfl
  rw [ek, ht, he, ep', eo]
  simp only [Option.bind_eq_bind, Option.bind_some, hzM, hzI, f0, c1, c2, not_true_eq_false, ↓reduceIte]
  have hof : List.ofFn pf.ohFinals = ohFinals.map (V d w ps) := by
    simp only [List.ofFn_succ, List.ofFn_zero, hoh]; rfl
  have hind : Spine.BinExtShout.gammaSum (ch 61) (pf.prodFinals ++ List.ofFn pf.ohFinals) = X d w indTarget := by
    rw [f3, Spine.BinExtShout.gammaSum, gammaSum_eq, hpf, hof, ← hgamma, ← List.map_append]; grind
  rw [hind, ← htauI, ← hgamma]; rfl

omit [DecidableEq F] in
/-- **The `k` rounds from the degree-two chain rows.** With `Chain.deg2` at
    `[lv, kl, 14]` holding, lane `kl` slot 0 holding the read claim, its
    lanes' slots 1–2 the `k` messages and slot 3 the draws from 10 on, and
    the `k_final` parameter word pointing at slot 0 of lane `kl + 14`, the
    `k` reduction of `BinExtShoutSpec::verify` lands on `k_final`: the
    hypothesis `hk` of `verifies`. The cell facts are the recorder's
    (`standard_unified.rs`: `equal(K, bs_read)`, `Writer::rounds(K, ..)`,
    `bs_k_final = (K + log_k) * 8`). -/
theorem k_of_rows (hd : d.Lawful) (pf : Spine.BinExtShout.Proof F) (ch : Nat → F) (lv kl : Nat)
    (rows : ∀ r ∈ Chain.deg2Rows, (r.inst [lv, kl, 14] []).Holds d 3 w)
    (hread : ChainSound.C d w kl 0 = pf.read) (hmsg : ChainSound.quadMsgs d w kl 14 = pf.kRounds)
    (hch : ∀ i, i < 14 → ChainSound.C d w (kl + i) 3 = ch (10 + i))
    (hkf : ps.getD 2 0 = (kl + 14) * 8) :
    (Spine.Sumcheck.verifyQuad pf.read pf.kRounds 14 ch 10).map (·.2) = some (pv d w ps 2) := by
  have hc := ChainSound.deg2_chain hd [lv, kl, 14] rows
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hc
  have hlen : pf.kRounds.length = 14 := by rw [← hmsg]; simp [ChainSound.quadMsgs]
  simp only [Spine.Sumcheck.verifyQuad, hlen, ne_eq, not_true_eq_false, ↓reduceIte, Option.map_some]
  rw [pv, hkf, ← Nat.add_zero ((kl + 14) * 8), ChainSound.X_eq_C, hc, hread, hmsg]
  congr 1
  symm
  exact Spine.Sumcheck.quadRounds_congr _ _ _ _ _ _ fun i hi => by
    rw [hlen] at hi; exact hch i hi

omit [DecidableEq F] in
/-- **The one-hot rounds from the degree-three chain rows.** With
    `Chain.deg3` at `[lv, ol, 13]` holding, lane `ol` slot 0 holding zero,
    its lanes' slots 1–3 the one-hot messages and slot 4 the draws from 48
    on, and the `oh_final` parameter word pointing at slot 0 of lane
    `ol + 13`, the one-hot reduction of `BinExtShoutSpec::verify` lands on
    `oh_final`: the hypothesis `hoh'` of `verifies`. The cell facts are the
    recorder's (`standard_unified.rs`: `push_lin(OH, 1, same(0))`,
    `Writer::rounds(OH, ..)`, `bs_oh_final = (OH + 13) * 8`); the node and
    inverse facts are `ChainSound.deg3_chain`'s, discharged over `BinExt320`
    as in `CyclePieces.cubic_chain`. -/
theorem oh_of_rows (hd : d.Lawful) (pf : Spine.BinExtShout.Proof F) (ch : Nat → F) (lv ol : Nat)
    (rows : ∀ r ∈ Chain.deg3Rows, (r.inst [lv, ol, 13] []).Holds d 3 w)
    (node : Nat → F) (inv : F → F) (h0 : node 0 = 0) (h1 : node 1 = 1)
    (h2 : node 2 = Limbs.eval d Chain.nodeX) (h3 : node 3 = Limbs.eval d Chain.nodeX + 1)
    (hK : Limbs.eval d Chain.nodeK =
      Limbs.eval d Chain.nodeX * Limbs.eval d Chain.nodeX + Limbs.eval d Chain.nodeX)
    (hinv : inv (Limbs.eval d Chain.nodeK * Limbs.eval d Chain.nodeK * Limbs.eval d Chain.nodeK *
        Limbs.eval d Chain.nodeK) *
      (Limbs.eval d Chain.nodeK * Limbs.eval d Chain.nodeK * Limbs.eval d Chain.nodeK *
        Limbs.eval d Chain.nodeK) = 1)
    (hzero : ChainSound.C d w ol 0 = 0) (hmsg : ChainSound.cubicMsgs d w ol 13 = pf.ohRounds)
    (hch : ∀ i, i < 13 → ChainSound.C d w (ol + i) 4 = ch (48 + i))
    (hof : ps.getD 4 0 = (ol + 13) * 8) :
    (Spine.Sumcheck.verifyRounds node inv 0 pf.ohRounds 13 3 ch 48).map (·.2) = some (pv d w ps 4) := by
  have hc := ChainSound.deg3_chain hd [lv, ol, 13] rows node inv h0 h1 h2 h3 hK hinv
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hc
  have hlen : pf.ohRounds.length = 13 := by rw [← hmsg]; simp [ChainSound.cubicMsgs]
  rw [hzero, hmsg] at hc
  have hcg := ChainSound.rounds_congr node inv 3 (ChainSound.cubicCh d w) ch pf.ohRounds ol 48 0 fun i hi => by
    rw [hlen] at hi; exact hch i hi
  rw [hcg] at hc
  simp only [Spine.Sumcheck.verifyRounds, hlen, ne_eq, not_true_eq_false, ↓reduceIte, hc, Option.map_some]
  rw [pv, hof, ← Nat.add_zero ((ol + 13) * 8), ChainSound.X_eq_C]

end Dsig.Sheetpan.BsSound
