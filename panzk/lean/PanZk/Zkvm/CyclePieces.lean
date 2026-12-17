import Dsig.Sheetpan.PinGateSound
import Dsig.Sheetpan.TargetSound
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

end PanZk.Zkvm.CyclePieces
