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
    answer plus `alpha ^ (finals + 4) * beta` times the multilinear extension
    of the child's `count` public words at `tau`. -/
theorem pin_total (p : PinGate.Params) (seg : Nat → Seg)
    (hbits : 3 ≤ p.tauR.length) (hcount : 0 < p.count) (hle : p.count ≤ 2 ^ p.tauR.length)
    (hfin : p.finals + 4 < 2 ^ 8) (h : (PinGate.piece p).Holds reading seg) :
    PinGateSound.X reading (seg 1) PinGate.total =
      PinGateSound.X reading (seg 1) PinGate.static +
        PinGateSound.X reading (seg 1) PinGate.alpha ^ (p.finals + 4) *
          PinGateSound.X reading (seg 1) PinGate.beta *
        PinGateSound.mle (fun k => PinGateSound.X reading (seg 1) (PinGate.tau + k))
          p.tauR.length p.count (PinGateSound.pin reading (seg 1)) :=
  PinGateSound.piece_total reading_lawful p seg hbits hcount hle hfin h

/-- **The target rows of a registered key, over `BinExt320`.** Any table
    that satisfies `Target.template` at parameter words `ps` has, in its
    total slot, `alpha ^ 4` times the Horner accumulation of the FFT and
    lookup values and the final triples, plus the registered correction. -/
theorem target_total (ps : List Nat) (seg : Nat → Seg)
    (h : (Target.template.piece ps).Holds reading seg) :
    TargetSound.X reading (seg 0) (Target.base + 3 + TargetSound.look ps + 3 * TargetSound.g ps 6) =
      TargetSound.alphaV reading (seg 0) ps ^ 4 * TargetSound.acc reading (seg 0) ps (TargetSound.g ps 6) +
        TargetSound.X reading (seg 0) Target.base :=
  TargetSound.total_eq reading_lawful seg rfl h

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

/-- **The FFT-GKR finals of a registered key finish `Radix4FftGkrSpec::verify`,
    over `BinExt320`.** Any table that satisfies `Fft.template` at parameter
    words naming a profile of `Fft.profiles`, with a proof's transcript
    recorded where the parameter words point (`FftSound.Recorded`), makes
    the transparent verifier `Radix4FftGkr.verify` (at the twiddle embedding
    `fft_emb`) accept and return the obligation the output slots hold. The
    recording hypotheses are the recorder's (`FftSound.verifies` names who
    discharges each). -/
theorem fft_verifies (p : Fft.Profile) (hp : p ∈ Fft.profiles) (ps : List Nat) (seg : Nat → Seg)
    (hps : ps.take 5 = p.header) (h : (Fft.template.piece ps).Holds reading seg)
    (bv : Nat) (pf : Dsig.Spine.Radix4FftGkr.Proof E) (ch : Nat → E) (hlen : pf.layers.length = p.layers)
    (hcw : GatesSound.pv reading (seg 0) ps 5 = pf.cwVal)
    (hr0 : ∀ i, i < p.d → GatesSound.pv reading (seg 0) ps (7 + i) = ch i)
    (hrec : FftSound.Recorded reading (seg 0) ps p ch 0 (p.d + bv) pf.layers) :
    Dsig.Spine.Radix4FftGkr.verify (FftSound.emb reading) (FftSound.specOf p bv) ch pf = some
      { r0 := (List.range p.d).map fun i => GatesSound.X reading (seg 0) (Fft.r0Out + i),
        rBatch := (List.range bv).map fun k => ch (p.d + k),
        rCoeffs := (List.range p.finalVars).map fun i => GatesSound.X reading (seg 0) (Fft.rCoeffsOut + i),
        cwVal := GatesSound.X reading (seg 0) Fft.cwOut, coeffsVal := GatesSound.X reading (seg 0) Fft.coeffsOut } :=
  FftSound.verifies reading_lawful gates_one p hp seg rfl hps h bv pf ch hlen hcw hr0 hrec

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

end PanZk.Zkvm.CyclePieces
