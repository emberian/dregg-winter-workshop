import Dsig.Sidecar.Weierstrass
import Dsig.Curves.Secp256k1

/-!
# `Dsig.Sidecar.Secp256k1` — secp256k1 ECDSA and key recovery as a layered circuit over `F_p`

`circuit` is one signature for the prime-field sidecar prover, over secp256k1's own base field
`p = 2^256 - 2^32 - 977`: the short-Weierstrass circuit `Dsig.Sidecar.Weierstrass.circuit` at
`inst` (Renes–Costello–Batina complete formulas, `a = 0`, `Dsig.Curves.Secp256k1.formulas`). It
checks `e G + r Q - s R = O` with `R = (r, y_R)` on the curve and `y_R`'s parity a committed bit:
`y_R` is committed as 256 bits (`Inst.ybits`), packed into its field element and compared with
`p` in the circuit's layers like `Q_x, Q_y < p` and `r, s < n` (`Dsig.Sidecar.LtTree`), with no
committed less-than witness, so the 1,943 slots fit a 2,048-slot block.

`secp256k1Sidecar_sound`: on every input on which `circuit` holds, `Rel` (`Dsig.Curves.Secp256k1`)
holds of the committed `Q = (Q_x, Q_y)`, `e`, `r`, `s` and parity `v`; with the group-law step
(`Secp256k1.GroupLaw`) that is `ecdsaVerify Q e r s` and `ecrecover e r s v = some Q`
(`secp256k1Sidecar_ecrecover`). `secp256k1Sidecar_batch_sound` is the same for `n` signatures in
power-of-two blocks (`stack n circuit circuit.lgStride`), each copy with its own one.

## Input slots (one signature)

The layout of `Dsig.Sidecar.Weierstrass` with:

| slots | contents |
|---|---|
| `769` | `v`, the parity of `y_R` (bit `0` of `y_R`) |
| `770 .. 1025` | bits of `r` |
| `1026 .. 1281` | bits of `s` |
| `1282 .. 1536` | bits `1 .. 255` of `y_R` |
| `1537 .. 1942` | field elements, table and accumulators |

`linkRange = (1, 768)`: `Q_x | Q_y | e` (the binary side hashes `Q` to the sender address and
computes `e` from the transaction). `pubBits` are slots `1 .. 1281`: proved on its own, the
verifier pins `Q`, `e`, `v`, `r` and `s`.
-/

namespace Dsig.Sidecar.Secp256k1

open Dsig.Curves.FieldProg Dsig.Curves.Secp256k1 Dsig.Emit.P256
open Dsig.Sidecar.Weierstrass (Inst slots qxSlots qySlots eSlots mem_slots_iff)

set_option autoImplicit false

/-! ## Layout -/

def vSlot : Nat := 769
def rSlots : List Nat := slots 770 256
def sSlots : List Nat := slots 1026 256
def yExtra : List Nat := slots 1282 255

/-- `(y² - x³) - 7` in register 7. -/
def onCurveProg : List FOp := [.mul 1 1, .mul 0 0, .mul 3 0, .const 7, .sub 2 4, .sub 6 5]

theorem onCurveProg_eval (w : Nat → BitVec 64) (x y : K) :
    (evalProg w [x, y] onCurveProg).getD 7 0 = (y * y - x * x * x) - Fin.ofNat p 7 := by
  simp [evalProg, evalOp, onCurveProg, List.getD_eq_getElem?_getD]

/-- The curve equation from the program's zero: `y² = x³ + 7` with canonical coordinates. -/
theorem onCurve_of_zero {x y : K} (h : (y * y - x * x * x) - Fin.ofNat p 7 = 0) :
    curve.onCurve x.val y.val = true := by
  have e : y * y = x * x * x + Fin.ofNat p 7 := by grind
  have hv := congrArg Fin.val e
  have h7 : (7 : Nat) % p = 7 := by decide
  simp only [Fin.val_mul, Fin.val_add, Fin.val_ofNat, h7] at hv
  simp only [Curve.onCurve, decide_eq_true_eq]
  refine ⟨x.isLt, y.isLt, ?_⟩
  have hcp : curve.p = p := rfl
  have hca : curve.a = 0 := rfl
  have hcb : curve.b = 7 := rfl
  simp only [Curve.mulP, hcp, hca, hcb, Nat.zero_mul, Nat.add_zero]
  rw [hv]

/-- secp256k1 in the short-Weierstrass circuit: `v` (bit `0` of `y_R`) between `e` and `r`, the
public bits `Q`, `e`, `v`, `r`, `s`. -/
def inst : Inst p where
  C := curve
  F := formulas
  prime := p_prime
  n_pos := by decide
  n_lt := n_lt_p
  big := by decide
  small := by decide
  curveProg := onCurveProg
  curveOut := 7
  curve_sound := fun w x y h => onCurve_of_zero (by rw [onCurveProg_eval] at h; exact h)
  rBase := 770
  sBase := 1026
  fb := 1537
  ybits := true
  yLow := [vSlot]
  yHigh := yExtra
  y_len := fun _ => by simp [yExtra, Weierstrass.slots_length]
  pubLen := 1281
  pub_mem := fun t ht => by
    simp only [qxSlots, qySlots, eSlots, yExtra, vSlot, List.mem_append, mem_slots_iff, List.mem_cons,
      List.not_mem_nil, or_false]
    omega

/-- **The per-signature secp256k1 circuit.** -/
def circuit : QCircuit p := Weierstrass.circuit inst

def inSize : Nat := Weierstrass.inSize inst

/-! ## Soundness -/

section Main

variable {input : Nat → K}

/-- **Soundness of the per-signature secp256k1 circuit.** On every input on which `circuit`
holds, the committed key `Q` (slots `1 .. 512`), digest `e` (`513 .. 768`), parity `v` (`769`),
`r` (`770 .. 1025`) and `s` (`1026 .. 1281`), read as little-endian integers, satisfy `Rel`:
`Q` and `R = (r, y_R)` are on the curve with canonical coordinates, `y_R` has parity `v`,
`r, s ∈ [1, n)`, and `e G + r Q - s R`, by the complete formulas, is the identity. -/
theorem secp256k1Sidecar_sound (h : circuit.Holds input) :
    Rel (bitsVal input qxSlots, bitsVal input qySlots) (bitsVal input eSlots) (bitsVal input rSlots)
      (bitsVal input sSlots) (input vSlot).val := by
  obtain ⟨hb, y, _, hy, he, hQ, hR, hr1, hrn, hs1, hsn, hz⟩ := Weierstrass.sound inst h
  refine ⟨y, ?_, he, hQ, hR, hr1, hrn, hs1, hsn, hz⟩
  rw [hy rfl]
  have hb1 : (input vSlot).val ≤ 1 := hb vSlot (by
    simp [Weierstrass.bitSlots, inst])
  show bitsVal input (vSlot :: yExtra) % 2 = _
  simp only [bitsVal]
  omega

/-- **The public slots are bits** whenever the circuit holds, so the prover's linear claim,
which pins each chunk of 128 public slots by its packed value, pins every public bit
(`bitsVal_of_packField`). -/
theorem pubBits_bits (h : circuit.Holds input) : Bits input circuit.pubBits :=
  Weierstrass.pubBits_bits inst h

/-- **The circuit gives `ecrecover` and ECDSA verification**, under the group-law step `hG`
(`Secp256k1.GroupLaw`: the complete formulas compute the group law of `E(F_p)`, a group of prime
order `n` generated by `G`; proved by `DsigReal.Secp256k1Group.groupLaw` in `dsig-v2/lean-real`,
with Mathlib's group law, and `DsigReal.EcdsaSidecar.secp256k1_ecrecover` states this theorem
without it). -/
theorem secp256k1Sidecar_ecrecover (hG : GroupLaw) (h : circuit.Holds input) :
    ecrecover (bitsVal input eSlots) (bitsVal input rSlots) (bitsVal input sSlots) (input vSlot).val =
        some (bitsVal input qxSlots, bitsVal input qySlots) ∧
      ecdsaVerify (bitsVal input qxSlots, bitsVal input qySlots) (bitsVal input eSlots) (bitsVal input rSlots)
        (bitsVal input sSlots) = true :=
  ⟨ecrecover_of_rel hG (secp256k1Sidecar_sound h), ecdsaVerify_of_rel hG (secp256k1Sidecar_sound h)⟩

/-- **Batches.** `n ≥ 1` signatures in power-of-two blocks (`stack n circuit circuit.lgStride`):
on every input on which the batch holds and every copy's slot `0` is one, each copy's block
satisfies `Rel`. `h` is discharged by a sidecar proof of the batch, `hones` by the sidecar's
linear claim pinning slot `0` of every input block to `1` (`dsig-sidecar/src/sidecar.rs`),
each up to that proof system's soundness error. -/
theorem secp256k1Sidecar_batch_sound (n : Nat) (hn : 0 < n)
    (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1) :
    ∀ i, i < n →
      Rel (bitsVal (sblock circuit circuit.lgStride i input) qxSlots,
          bitsVal (sblock circuit circuit.lgStride i input) qySlots)
        (bitsVal (sblock circuit circuit.lgStride i input) eSlots)
        (bitsVal (sblock circuit circuit.lgStride i input) rSlots)
        (bitsVal (sblock circuit circuit.lgStride i input) sSlots)
        (sblock circuit circuit.lgStride i input vSlot).val := fun i hi =>
  secp256k1Sidecar_sound (Weierstrass.batch_sound inst n hn h hones i hi)

end Main

/-! ## The artifact -/

/-- The bytes the prover loads (`dsig-v2/crates/dsig-sidecar/circuits/secp256k1_ecdsa.qcir`). -/
def artifact : ByteArray := encode circuit

#guard circuit.layers.length == 9
#guard circuit.layers.map (fun l => l.wires.length) == [6051, 3599, 3014, 2086, 1622, 1966, 1946, 1153, 1]
#guard circuit.stride 0 == inSize
#guard inSize == 1943
#guard circuit.lgStride 0 == 11
#guard decide circuit.WF
#guard artifact.size == 2388996
#guard fnv1a64 artifact == 7342271130838737647

end Dsig.Sidecar.Secp256k1
