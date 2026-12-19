import Dsig.Sheetpan.PinGateSound
import Dsig.Sheetpan.TargetSound
import Dsig.Sheetpan.FftSound
import Dsig.Sheetpan.BsSound
import PanZk.Zkvm.BinExtRecursion
import PanZk.Zkvm.BinExtVole

/-!
# The Lean-authored pieces of a cycle key, read over `BinExt320`

`Dsig.Sheetpan` states what each piece computes over any commutative ring
of characteristic 2 with a reading of table words. Here the reading is the
one `dsig-sheetpan` uses: the five low words of a slot are the limbs of a
`BinExt320` element, one word is a `GF(2^64)` element, and `frob k` is `k`
squarings.
-/

namespace PanZk.Zkvm.CyclePieces

open Dsig.BinField Dsig.Sheetpan Dsig.Sheetpan.Gen PanZk.Zkvm.BinExtVole

set_option autoImplicit false

abbrev E := BinExt320

/-- Words as `dsig-binfield` reads them. -/
def reading : Decode E where
  ext a b c d e := BinExt320.ofWords a.toNat b.toNat c.toNat d.toNat e.toNat
  gf a := BinExt320.ofWords a.toNat 0 0 0 0
  frob k x := x ^ 2 ^ k

theorem reading_lawful : reading.Lawful where
  zero := by decide +kernel
  frob _ _ := rfl
  char2 x := binExt_add_self x

/-- **The pin rows of a registered key, over `BinExt320`.** Any table that
    satisfies `PinGate.piece p` has, in its total lane, the registered static
    answer plus `alpha ^ power * beta` times the multilinear extension
    of the child's `count` public words at `tau`. -/
theorem pin_total (p : PinGate.Params) (seg : Nat → Seg)
    (hbits : 3 ≤ p.tauR.length) (hcount : 0 < p.count) (hle : p.count ≤ 2 ^ p.tauR.length)
    (hfin : p.power < 2 ^ 8) (h : (PinGate.piece p).Holds reading seg) :
    PinGateSound.X reading (seg 1) PinGate.total =
      PinGateSound.X reading (seg 1) PinGate.static +
        PinGateSound.X reading (seg 1) PinGate.alpha ^ p.power *
          PinGateSound.X reading (seg 1) PinGate.beta *
        PinGateSound.mle (fun k => PinGateSound.X reading (seg 1) (PinGate.tau + k))
          p.tauR.length p.count (PinGateSound.pin reading (seg 1)) :=
  PinGateSound.piece_total reading_lawful p seg hbits hcount hle hfin h

/-- **The target rows of a registered key, over `BinExt320`.** Any table
    that satisfies `Target.template` at parameter words `ps` naming
    `np ≥ 1` prior claims (word 12) has, in its total slot, `alpha ^ np`
    times the Horner accumulation of the FFT and lookup values and the final
    triples, plus the registered correction. -/
theorem target_total (ps : List Nat) (seg : Nat → Seg)
    (h : (Target.template.piece ps).Holds reading seg) (hnp : 0 < TargetSound.g ps 12) :
    TargetSound.X reading (seg 0) (Target.base + 3 + TargetSound.look ps + 3 * TargetSound.g ps 6) =
      TargetSound.alphaV reading (seg 0) ps ^ TargetSound.g ps 12 *
          TargetSound.acc reading (seg 0) ps (TargetSound.g ps 6) +
        TargetSound.X reading (seg 0) Target.base :=
  TargetSound.total_eq reading_lawful seg rfl h hnp

/-- The constant one of the `Gates` rows reads as `1`. -/
theorem gates_one : GatesSound.T reading Gates.one = 1 := by
  simp only [GatesSound.T, Limbs.eval, Gates.one, reading]; decide +kernel

/-- The `Gates` rows' equality product is `eq_eval` of `dsig_binfield::poly`
    (`BinExtRecursion.eqEvalChar2`). -/
theorem eq_prod : ∀ xs ys : List E,
    GatesSound.eqProd (GatesSound.T reading Gates.one) xs ys = BinExtRecursion.eqEvalChar2 xs ys
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    rw [GatesSound.eqProd, BinExtRecursion.eqEvalChar2, eq_prod xs ys, gates_one]

/-- The twiddle embedding of the FFT rows under `reading` is
    `BinExt::from_gf64`: the word in limb 0, the other limbs zero. -/
theorem fft_emb (x : GF2_64) : FftSound.emb reading x = BinExt320.ofWords x.val 0 0 0 0 := by
  simp only [FftSound.emb, GatesSound.T, Limbs.eval, Gates.gfL, reading]
  have hx : x.val.toUInt64.toNat = x.val := by simp [Nat.mod_eq_of_lt x.isLt]
  rw [hx]; rfl

/-- **The FFT-GKR finals and round chains of a registered key accept as
    `Radix4FftGkrSpec::verify`, over `BinExt320`.** Any table that satisfies
    `Fft.template` at parameter words naming a profile of `Fft.profiles`,
    with each layer's round chain registered as `Chain.deg4` where the
    parameter words point (`FftSound.Placed`) and a proof's transcript
    recorded there (`FftSound.Recorded`), makes the transparent verifier
    `Radix4FftGkr.verify` (at the twiddle embedding `fft_emb`) accept and
    return the obligation the output slots hold. `FftSound.verifies_rows`
    names who discharges each hypothesis. -/
theorem fft_verifies (p : Fft.Profile) (hp : p ∈ Fft.profiles) (ps : List Nat) (seg : Nat → Seg)
    (hps : ps.take 5 = p.header) (h : (Fft.template.piece ps).Holds reading seg)
    (bv : Nat) (pf : Dsig.Spine.Radix4FftGkr.Proof E) (ch : Nat → E) (hlen : pf.layers.length = p.layers)
    (hcw : GatesSound.pv reading (seg 0) ps 5 = pf.cwVal)
    (hr0 : ∀ i, i < p.d → GatesSound.pv reading (seg 0) ps (7 + i) = ch i)
    (hrec : FftSound.Recorded reading (seg 0) ps p ch 0 (p.d + bv) pf.layers)
    (lv : Nat) (start t3 : Nat → Nat)
    (hpl : ∀ i (hi : i < pf.layers.length), FftSound.Placed reading (seg 0) ps p lv start t3 i pf.layers[i]) :
    Dsig.Spine.Radix4FftGkr.verify (FftSound.emb reading) (FftSound.specOf p bv) ch pf = some
      { r0 := (List.range p.d).map fun i => GatesSound.X reading (seg 0) (Fft.r0Out + i),
        rBatch := (List.range bv).map fun k => ch (p.d + k),
        rCoeffs := (List.range p.finalVars).map fun i => GatesSound.X reading (seg 0) (Fft.rCoeffsOut + i),
        cwVal := GatesSound.X reading (seg 0) Fft.cwOut, coeffsVal := GatesSound.X reading (seg 0) Fft.coeffsOut } :=
  FftSound.verifies_rows reading_lawful gates_one p hp seg rfl hps h bv pf ch hlen hcw hr0 hrec lv start t3 hpl

/-- **The BinExtShout finals of a registered SFR2 key, over `BinExt320`.**
    Any table that satisfies `Bs.template` at parameter words `ps` has
    `k_final = t_val * e_val`, `prod_final = eq(tau_i, r_i) * Π prod_finals`,
    `oh_final = (eq(tau_m, z_m) + Π (tau_m ++ z_m)) * eq(tau_i2, z_i) * hot`, and
    the indicator target `Σ_k gamma^k x_k` (the equality products are
    `eqEvalChar2` by `eq_prod`). -/
theorem bs_finals (ps : List Nat) (seg : Nat → Seg) (h : (Bs.template.piece ps).Holds reading seg) :
    let v := GatesSound.V reading (seg 0) ps
    let pv := GatesSound.pv reading (seg 0) ps
    let o := GatesSound.T reading Gates.one
    pv 2 = pv 0 * pv 1 ∧
    pv 3 = GatesSound.eqProd o (Bs.tauI.map v) (Bs.rI.map v) * GatesSound.listProd (Bs.prodFinals.map v) ∧
    pv 4 = (GatesSound.eqProd o (Bs.tauM.map v) (Bs.zM.map v) +
        GatesSound.listProd ((Bs.tauM ++ Bs.zM).map v)) *
      GatesSound.eqProd o (Bs.tauI2.map v) (Bs.zI.map v) * BsSound.hotPoly o (pv 5) (fun i => pv (14 + i)) ∧
    GatesSound.X reading (seg 0) Bs.indTarget =
      GatesSound.hornerEval (pv 6) ((Bs.prodFinals ++ Bs.ohFinals).map v) :=
  BsSound.finals reading_lawful seg rfl h

/-- `Field::domain_node` of `BinExt`: `from_gf64(GF2_64(i))`. -/
def node (i : Nat) : E := BinExt320.ofWords i 0 0 0 0

/-- **The BinExtShout finals of a registered SFR2 key finish
    `BinExtShoutSpec::verify`, over `BinExt320`.** Any table that satisfies
    `Bs.template` at parameter words `ps`, with a proof's transcript recorded
    where the parameter words point and its three round chains reducing to
    the final cells, makes `BinExtShout.verify` (at `BinExt`'s nodes and
    inverse) accept and return the obligation those cells hold.
    `BsSound.verifies` names who discharges each hypothesis. -/
theorem bs_verifies (ps : List Nat) (seg : Nat → Seg) (h : (Bs.template.piece ps).Holds reading seg)
    (pf : Dsig.Spine.BinExtShout.Proof E) (ch : Nat → E)
    (ht : pf.tVal = GatesSound.pv reading (seg 0) ps 0) (he : pf.eVal = GatesSound.pv reading (seg 0) ps 1)
    (hpf : pf.prodFinals = Bs.prodFinals.map (GatesSound.V reading (seg 0) ps))
    (hoh : ∀ i : Fin 6, pf.ohFinals i = GatesSound.pv reading (seg 0) ps (14 + i))
    (htauI : Bs.tauI.map (GatesSound.V reading (seg 0) ps) = Dsig.Spine.BinExtShout.draws ch 0 10)
    (hrI : Bs.rI.map (GatesSound.V reading (seg 0) ps) = Dsig.Spine.BinExtShout.draws ch 24 10)
    (htauM : Bs.tauM.map (GatesSound.V reading (seg 0) ps) = Dsig.Spine.BinExtShout.draws ch 34 3)
    (htauI2 : Bs.tauI2.map (GatesSound.V reading (seg 0) ps) = Dsig.Spine.BinExtShout.draws ch 37 10)
    (hz : (Bs.zM ++ Bs.zI).map (GatesSound.V reading (seg 0) ps) = Dsig.Spine.BinExtShout.draws ch 48 13)
    (hbeta : GatesSound.pv reading (seg 0) ps 5 = ch 47) (hgamma : GatesSound.pv reading (seg 0) ps 6 = ch 61)
    (hk : (Dsig.Spine.Sumcheck.verifyQuad pf.read pf.kRounds 14 ch 10).map (·.2) =
      some (GatesSound.pv reading (seg 0) ps 2))
    (hprod : (Dsig.Spine.Sumcheck.verifyRounds node BinExt320.inv pf.eVal pf.prodRounds 10 8 ch 24).map (·.2) =
      some (GatesSound.pv reading (seg 0) ps 3))
    (hoh' : (Dsig.Spine.Sumcheck.verifyRounds node BinExt320.inv 0 pf.ohRounds 13 3 ch 48).map (·.2) =
      some (GatesSound.pv reading (seg 0) ps 4)) :
    Dsig.Spine.BinExtShout.verify node BinExt320.inv BsSound.spec ch pf = some
      { tauI := Bs.tauI.map (GatesSound.V reading (seg 0) ps), rK := Dsig.Spine.BinExtShout.draws ch 10 14,
        rI := Bs.rI.map (GatesSound.V reading (seg 0) ps), zM := Bs.zM.map (GatesSound.V reading (seg 0) ps),
        zI := Bs.zI.map (GatesSound.V reading (seg 0) ps), gammaInd := GatesSound.pv reading (seg 0) ps 6,
        read := pf.read, tVal := GatesSound.pv reading (seg 0) ps 0,
        indTarget := GatesSound.X reading (seg 0) Bs.indTarget } :=
  BsSound.verifies reading_lawful gates_one seg rfl h node BinExt320.inv pf ch ht he hpf hoh htauI hrI htauM
    htauI2 hz hbeta hgamma hk hprod hoh'

/-- **The degree-three round chains of a registered key, over `BinExt320`.**
    Wherever the rows of `Chain.deg3` at parameter words `ps` hold (as their
    own region or appended to a region with eight slots to a lane),
    `dsig_field::sumcheck`'s degree-three rounds at `BinExt`'s nodes and
    inverse accept the lanes' `[p0, p2, p3]` messages from the claim in
    lane `start`, each at the challenge in its slot 4, and reduce it to the
    claim in lane `start + count`. No hypothesis beyond the rows. -/
theorem cubic_chain (ps : List Nat) (w : Seg)
    (h : ∀ r ∈ Chain.deg3Rows, (r.inst ps []).Holds reading 3 w) :
    Dsig.Spine.Sumcheck.rounds node BinExt320.inv 3 (ChainSound.cubicCh reading w) (ps.getD 1 0)
        (ChainSound.C reading w (ps.getD 1 0) 0)
        (ChainSound.cubicMsgs reading w (ps.getD 1 0) (ps.getD 2 0)) =
      some (ChainSound.C reading w (ps.getD 1 0 + ps.getD 2 0) 0) := by
  have hne : Limbs.eval reading Chain.nodeK * Limbs.eval reading Chain.nodeK * Limbs.eval reading Chain.nodeK *
      Limbs.eval reading Chain.nodeK ≠ 0 := by decide +kernel
  refine ChainSound.deg3_chain reading_lawful ps h node BinExt320.inv (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  have := Lean.Grind.Field.mul_inv_cancel hne
  rw [Lean.Grind.CommSemiring.mul_comm]
  exact this

end PanZk.Zkvm.CyclePieces
