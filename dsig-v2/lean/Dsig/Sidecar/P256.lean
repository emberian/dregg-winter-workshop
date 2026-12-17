import Dsig.Sidecar.Weierstrass
import Dsig.Curves.P256

/-!
# `Dsig.Sidecar.P256` — P-256 ECDSA as a layered circuit over `F_p`

`circuit` is one signature for the prime-field sidecar prover, over P-256's own base field
`p = 2^256 - 2^224 + 2^192 + 2^96 - 1`: the short-Weierstrass circuit
`Dsig.Sidecar.Weierstrass.circuit` at `inst` (Renes–Costello–Batina complete formulas,
`a = -3`, `Dsig.Curves.P256.formulas`). It checks `e G + r Q - s R = O` with `R = (r, y_R)` on the
curve for a committed `y_R`, with `y_R` only a field element (`Inst.ybits` false): `y_R` is one field-element
slot (canonical as an element of `F_p`, with no bits), and `Q_x, Q_y < p`, `r, s < n` are
computed in the circuit's layers from the bits (`Dsig.Sidecar.LtTree`) with nothing committed, so
the 1,687 slots fit a 2,048-slot block. It serves the passkey proof (`panzk/crates/panzk-passkey`): the
binary-field side hashes the client data and the key, and the MAC link ties its bits of `Q_x`,
`Q_y` and `e` to slots `1 .. 768` here.

`p256Sidecar_sound`: on every input on which `circuit` holds, `Rel` (`Dsig.Curves.P256`) holds of
the committed `Q = (Q_x, Q_y)`, `e`, `r` and `s`; with the group-law step (`P256.GroupLaw`) that
is `ecdsaP256Verify Q e r s` (`p256Sidecar_verify`). `p256Sidecar_batch_sound` is the same for
`n` signatures in power-of-two blocks, each copy with its own one.

## Input slots (one signature)

| slots | contents |
|---|---|
| `0` | the one |
| `1 .. 768` | bits of `Q_x`, `Q_y`, `e` (least significant first): `linkRange` and `pubBits` |
| `769 .. 1024` | bits of `r` |
| `1025 .. 1280` | bits of `s` |
| `1281 .. 1287` | `Q_x, Q_y, r, s, y_R, r⁻¹, s⁻¹` as field elements |
| `1288 .. 1299` | `G + Q`, `G - R`, `Q - R`, `G + Q - R` (projective, three slots each) |
| `1300 .. 1686` | the accumulator `A_c` after `2 c` bit positions, `c = 0 .. 128`, three slots each |

`r`, `s` and `y_R` are private: in linked mode the prover pins no public slot outside the link
range, and stand-alone it pins `Q` and `e`. Everything from slot `769` on is witness the prover
computes from `(Q, e, r, s)` (`Dsig.Sidecar.P256Witness`).
-/

namespace Dsig.Sidecar.P256

open Dsig.Curves.FieldProg Dsig.Curves.P256 Dsig.Emit.P256
open Dsig.Sidecar.Weierstrass (Inst slots qxSlots qySlots eSlots mem_slots_iff)

set_option autoImplicit false

/-! ## Layout -/

def rSlots : List Nat := slots 769 256
def sSlots : List Nat := slots 1025 256

/-- `y² - (x³ + a x + b)` in register 10. -/
def curveProg : List FOp :=
  [.mul 1 1, .mul 0 0, .mul 3 0, .const p256.a, .mul 5 0, .const p256.b, .add 4 6, .add 8 7, .sub 2 9]

theorem curveProg_eval (w : Nat → BitVec 64) (x y : K) :
    (evalProg w [x, y] curveProg).getD 10 0 =
      y * y - (x * x * x + Fin.ofNat p p256.a * x + Fin.ofNat p p256.b) := by
  simp [evalProg, evalOp, curveProg, List.getD_eq_getElem?_getD]

theorem mod_add3 (X v b : Nat) : ((X + v % p) % p + b) % p = (X + v + b) % p := by
  rw [Nat.mod_add_mod, Nat.add_right_comm, Nat.add_mod_mod, Nat.add_right_comm]

/-- The curve equation from the program's zero: `y² = x³ - 3 x + b` with canonical coordinates. -/
theorem onCurve_of_zero {x y : K} (h : y * y - (x * x * x + Fin.ofNat p p256.a * x + Fin.ofNat p p256.b) = 0) :
    p256.onCurve x.val y.val = true := by
  have e : y * y = x * x * x + Fin.ofNat p p256.a * x + Fin.ofNat p p256.b := by grind
  have hv := congrArg Fin.val e
  have ha : p256.a % p = p256.a := by decide
  have hb : p256.b % p = p256.b := by decide
  simp only [Fin.val_mul, Fin.val_add, Fin.val_ofNat, ha, hb] at hv
  simp only [Curve.onCurve, decide_eq_true_eq, Curve.mulP, p_eq]
  refine ⟨x.isLt, y.isLt, ?_⟩
  rw [hv, mod_add3]

/-- P-256 in the short-Weierstrass circuit: `r`, `s`, `y_R` after `e`, the public bits `Q` and
`e`. -/
def inst : Inst p where
  C := p256
  F := formulas
  prime := p_prime
  n_pos := by decide
  n_lt := n_lt_p
  big := by decide
  small := by decide
  curveProg := curveProg
  curveOut := 10
  curve_sound := fun w x y h => onCurve_of_zero (by rw [curveProg_eval] at h; exact h)
  rBase := 769
  sBase := 1025
  fb := 1281
  ybits := false
  yLow := []
  yHigh := []
  y_len := fun h => absurd h (by decide)
  pubLen := 768
  pub_mem := fun t ht => by
    simp only [qxSlots, qySlots, eSlots, List.mem_append, mem_slots_iff]
    omega

/-- **The per-signature P-256 circuit.** -/
def circuit : QCircuit p := Weierstrass.circuit inst

def inSize : Nat := Weierstrass.inSize inst

/-! ## Soundness -/

section Main

variable {input : Nat → K}

/-- **Soundness of the per-signature P-256 circuit.** On every input on which `circuit` holds,
the committed key `Q` (slots `1 .. 512`), digest `e` (`513 .. 768`), `r` (`769 .. 1024`) and `s`
(`1025 .. 1280`), read as little-endian integers, satisfy `Rel`: `Q` and `R = (r, y_R)` (for
`y_R` the value of slot `1285`) are on the curve with canonical coordinates,
`r, s ∈ [1, n)`, `e < 2^256`, and `e G + r Q - s R`, by the complete formulas, is the identity. -/
theorem p256Sidecar_sound (h : circuit.Holds input) :
    Rel (bitsVal input qxSlots, bitsVal input qySlots) (bitsVal input eSlots) (bitsVal input rSlots)
      (bitsVal input sSlots) := by
  obtain ⟨_, y, _, _, he, hQ, hR, hr1, hrn, hs1, hsn, hz⟩ := Weierstrass.sound inst h
  exact ⟨y, he, hQ, hR, hr1, hrn, hs1, hsn, hz⟩

/-- **The public slots are bits** whenever the circuit holds: slots `1 .. 768`, the bits of `Q`
and `e` the MAC link ties to the binary-field proof. -/
theorem pubBits_bits (h : circuit.Holds input) : Bits input circuit.pubBits :=
  Weierstrass.pubBits_bits inst h

theorem pubBits_eq : circuit.pubBits = (List.range 768).map (· + 1) := by
  unfold circuit Weierstrass.circuit; exact compile_pubBits ..

theorem linkRange_eq : circuit.linkRange = (1, 768) := by
  unfold circuit Weierstrass.circuit compile; rfl

/-- **The circuit gives ECDSA verification**, under the group-law step `hG` (`P256.GroupLaw`: the
complete formulas compute the group law of `E(F_p)`, a group of prime order `n` generated by
`G`; proved by `DsigReal.P256Group.groupLaw` in `dsig-v2/lean-real`, with Mathlib's group law,
and `DsigReal.EcdsaSidecar.p256_verify` states this theorem without it). -/
theorem p256Sidecar_verify (hG : GroupLaw) (h : circuit.Holds input) :
    ecdsaP256Verify (bitsVal input qxSlots, bitsVal input qySlots) (bitsVal input eSlots)
      (bitsVal input rSlots) (bitsVal input sSlots) = true :=
  ecdsaVerify_of_rel hG (p256Sidecar_sound h)

/-- **Batches.** `n ≥ 1` signatures in power-of-two blocks (`stack n circuit circuit.lgStride`):
on every input on which the batch holds and every copy's slot `0` is one, each copy's block
satisfies `Rel`. `h` is discharged by a sidecar proof of the batch, `hones` by the sidecar's
linear claim pinning slot `0` of every input block to `1` (`dsig-sidecar/src/sidecar.rs`),
each up to that proof system's soundness error. -/
theorem p256Sidecar_batch_sound (n : Nat) (hn : 0 < n)
    (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1) :
    ∀ i, i < n →
      Rel (bitsVal (sblock circuit circuit.lgStride i input) qxSlots,
          bitsVal (sblock circuit circuit.lgStride i input) qySlots)
        (bitsVal (sblock circuit circuit.lgStride i input) eSlots)
        (bitsVal (sblock circuit circuit.lgStride i input) rSlots)
        (bitsVal (sblock circuit circuit.lgStride i input) sSlots) := fun i hi =>
  p256Sidecar_sound (Weierstrass.batch_sound inst n hn h hones i hi)

end Main

/-! ## The artifact -/

/-- The bytes the prover loads (`dsig-v2/crates/dsig-sidecar/circuits/p256_ecdsa.qcir`). -/
def artifact : ByteArray := encode circuit

#guard circuit.layers.length == 9
#guard circuit.layers.map (fun l => l.wires.length) == [5925, 3470, 2949, 2053, 1605, 2085, 1941, 1153, 1]
#guard circuit.stride 0 == inSize
#guard inSize == 1687
#guard circuit.lgStride 0 == 11
#guard decide circuit.WF
#guard artifact.size == 3393980
#guard fnv1a64 artifact == 5998078771966852814

end Dsig.Sidecar.P256
