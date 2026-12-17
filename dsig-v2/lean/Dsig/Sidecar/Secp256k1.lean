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
| `769 .. 1024` | bits of `r` |
| `1025 .. 1280` | bits of `s` |
| `1281` | `v`, the parity of `y_R` (bit `0` of `y_R`) |
| `1282 .. 1536` | bits `1 .. 255` of `y_R` |
| `1537 .. 1942` | field elements, table and accumulators |

`pubBits` and `linkRange` are both slots `1 .. 1281`, `Q_x | Q_y | e | r | s | v`: proved on its
own, the verifier pins them; in linked mode the parity link (`Dsig.Sidecar.ParityLink`) ties all
of them, at link positions `2^11 i + s`, to the binary side, which hashes `Q` to the sender
address, computes `e` from the transaction and reads `r`, `s` and `v` from its signature
(`linkBit`, `slotBit`, `linked_of_bits_eq`, `Linked`, `linked_ecrecover`).
-/

namespace Dsig.Sidecar.Secp256k1

open Dsig.Curves.FieldProg Dsig.Curves.Secp256k1 Dsig.Emit.P256
open Dsig.Sidecar.Weierstrass (Inst slots qxSlots qySlots eSlots mem_slots_iff)

set_option autoImplicit false

/-! ## Layout -/

def rSlots : List Nat := slots 769 256
def sSlots : List Nat := slots 1025 256
def vSlot : Nat := 1281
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

/-- secp256k1 in the short-Weierstrass circuit: the bits of `y_R` after `s`, the public bits `Q`,
`e`, `r`, `s` and `v` (bit `0` of `y_R`). -/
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
  rBase := 769
  sBase := 1025
  fb := 1537
  ybits := true
  yBitSlots := vSlot :: yExtra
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
holds, the committed key `Q` (slots `1 .. 512`), digest `e` (`513 .. 768`), `r` (`769 .. 1024`),
`s` (`1025 .. 1280`) and parity `v` (`1281`), read as little-endian integers, satisfy `Rel`:
`Q` and `R = (r, y_R)` are on the curve with canonical coordinates, `y_R` has parity `v`,
`r, s ∈ [1, n)`, and `e G + r Q - s R`, by the complete formulas, is the identity. -/
theorem secp256k1Sidecar_sound (h : circuit.Holds input) :
    Rel (bitsVal input qxSlots, bitsVal input qySlots) (bitsVal input eSlots) (bitsVal input rSlots)
      (bitsVal input sSlots) (input vSlot).val := by
  obtain ⟨hb, y, _, hy, he, hQ, hR, hr1, hrn, hs1, hsn, hz⟩ := Weierstrass.sound inst h
  refine ⟨y, ?_, he, hQ, hR, hr1, hrn, hs1, hsn, hz⟩
  rw [hy rfl]
  have hb1 : (input vSlot).val ≤ 1 := hb vSlot (by
    simp [Weierstrass.bitSlots, Weierstrass.yBits, inst])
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

/-! ## `n` copies linked to a binary-side proof

In linked mode a tensor MAC over `GF(2^128)` ties each copy's public bits to the words of a proof
on the binary side (`Dsig.Sidecar.ParityLink`, `dsig-sidecar/src/parity_link.rs`; for the EVM,
the transaction's words in evmlift's signature circuit, `Dreggference.Evm.TxSigCircuit`). Both
sides lay their bits out at link positions `p = 2^11 i + s`, copy `i`'s slot `s` (the block stride,
`circuit.lgStride 0 = 11`): slots `1 .. 1281` of copies `i < n` carry `Q_x | Q_y | e | r | s | v`
(256 bits each, least significant first, then the parity), every other position is `0`. The binary
side's bit is `linkBit`, the sidecar's `slotBit`. `ParityLink.BitRep.link_bits` gives `slotBit =
linkBit` at every position (or a challenge in a set it counts), `linked_of_bits_eq` turns that into
`Linked`, and `linked_ecrecover` reads the batch's statement on the binary side's integers. -/

/-- The integers one copy links: the key, the digest, the signature and the parity. -/
structure LinkVals where
  qx : Nat
  qy : Nat
  e : Nat
  r : Nat
  s : Nat
  v : Nat

/-- Bit `t` of a copy's linked string: bit `t % 256` of `Q_x, Q_y, e, r, s` for `t < 1280`, then
`v`'s bit `0`. -/
def LinkVals.bit (x : LinkVals) (t : Nat) : Bool :=
  if t < 1280 then ([x.qx, x.qy, x.e, x.r, x.s].getD (t / 256) 0).testBit (t % 256) else x.v.testBit 0

/-- **The binary side's bit at link position `p = 2^11 i + s`**: bit `s - 1` of copy `i`'s linked
integers when `i < n` and `1 ≤ s ≤ 1281`, else `0`. -/
def linkBit (vals : Nat → LinkVals) (n p : Nat) : Nat :=
  if p / 2 ^ 11 < n ∧ 1 ≤ p % 2 ^ 11 ∧ p % 2 ^ 11 ≤ 1281 then
    ((vals (p / 2 ^ 11)).bit (p % 2 ^ 11 - 1)).toNat
  else 0

/-- **The sidecar's bit at link position `p = 2^11 i + s`**: copy `i`'s slot `s` when `i < n` and
`1 ≤ s ≤ 1281`, else `0`. -/
def slotBit (n : Nat) (input : Nat → K) (p : Nat) : Nat :=
  if p / 2 ^ 11 < n ∧ 1 ≤ p % 2 ^ 11 ∧ p % 2 ^ 11 ≤ 1281 then
    (sblock circuit circuit.lgStride (p / 2 ^ 11) input (p % 2 ^ 11)).val
  else 0

/-- **The equality the MAC binds**, copy by copy: slot `1 + t` of copy `i`'s block holds bit `t` of
copy `i`'s linked integers. -/
def Linked (n : Nat) (input : Nat → K) (vals : Nat → LinkVals) : Prop :=
  ∀ i, i < n → ∀ t, t < 1281 → (sblock circuit circuit.lgStride i input (1 + t)).val = ((vals i).bit t).toNat

/-- **Equal bits at every link position give `Linked`**: position `2^11 i + 1 + t` is slot `1 + t`
of copy `i` on the sidecar and bit `t` of copy `i`'s integers on the binary side. -/
theorem linked_of_bits_eq {n : Nat} {input : Nat → K} {vals : Nat → LinkVals}
    (h : ∀ p, p < 2 ^ 11 * n → slotBit n input p = linkBit vals n p) : Linked n input vals := by
  intro i hi t ht
  have hlt : 2 ^ 11 * i + (1 + t) < 2 ^ 11 * n := by
    have : 2 ^ 11 * (i + 1) ≤ 2 ^ 11 * n := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at this
    omega
  have e := h _ hlt
  have hd : (2 ^ 11 * i + (1 + t)) / 2 ^ 11 = i := by omega
  have hm : (2 ^ 11 * i + (1 + t)) % 2 ^ 11 = 1 + t := by omega
  have hc : i < n ∧ 1 ≤ 1 + t ∧ 1 + t ≤ 1281 := ⟨hi, by omega, by omega⟩
  simp only [slotBit, linkBit, hd, hm, hc, and_self, ↓reduceIte, show 1 + t - 1 = t by omega] at e
  exact e

/-- **The sidecar's link bits are bits** when the batch holds with every copy's slot `0` one
(`ParityLink.BitRep.link_bits` asks this of the prime side). -/
theorem slotBit_le_one {n : Nat} (hn : 0 < n) {input : Nat → K}
    (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1) (p : Nat) :
    slotBit n input p ≤ 1 := by
  unfold slotBit
  split
  · rename_i hc
    have hb := pubBits_bits (Weierstrass.batch_sound inst n hn h hones _ hc.1)
    apply hb
    have hp : circuit.pubBits = (List.range 1281).map (· + 1) := by
      show (Weierstrass.circuit inst).pubBits = _
      unfold Weierstrass.circuit
      exact compile_pubBits ..
    rw [hp, List.mem_map]
    exact ⟨p % 2 ^ 11 - 1, List.mem_range.2 (by omega), by omega⟩
  · exact Nat.zero_le _

/-- Slots holding the bits of an integer below `2^256` hold its value. -/
theorem bitsVal_of_bits {input : Nat → K} {base x : Nat} (hx : x < 2 ^ 256)
    (h : ∀ t, t < 256 → (input (base + t)).val = (x.testBit t).toNat) : bitsVal input (slots base 256) = x := by
  have hb : Bits input (slots base 256) := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    rw [h t (List.mem_range.1 ht)]
    exact Bool.toNat_le _
  have hl : (slots base 256).length = 256 := Weierstrass.slots_length _ _
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 256
  · rw [bitsVal_testBit hb i (by rw [hl]; exact hi), Weierstrass.slots_getD _ _ _ hi, h i hi]
    cases x.testBit i <;> rfl
  · have h1 := bitsVal_lt hb
    rw [hl] at h1
    have hp : 2 ^ 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- **`n` linked copies give `ecrecover` of the binary side's integers.** If the batch holds with
every copy's slot `0` one, the copies are `Linked` to `vals`, and each copy's integers are below
`2^256` with `v` below 2, then for every copy `ecrecover e r s v = some (Q_x, Q_y)` and
`ecdsaVerify (Q_x, Q_y) e r s`.

Who discharges the hypotheses: `hG` is `DsigReal.Secp256k1Group.groupLaw` (`dsig-v2/lean-real`);
`h` and `hones` the sidecar proof's verification (`secp256k1Sidecar_batch_sound`); `hL` the
parity link: `ParityLink.BitRep.link_bits` with the sidecar's bits `slotBit n input` (bits by
`slotBit_le_one`) and the binary side's `linkBit vals n` gives equal bits at every position below
`2^11 n` unless the challenge lies in a set of at most `((k+1) 2^(128 k))^R` of the `2^(128 (k+1) R)`
challenges, and `linked_of_bits_eq` turns equal bits into `hL`; `hv` the binary side's words
(each 256-bit word is below `2^256`; the parity word is checked to be a bit there). -/
theorem linked_ecrecover (hG : GroupLaw) (n : Nat) (hn : 0 < n)
    (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1)
    {vals : Nat → LinkVals} (hL : Linked n input vals)
    (hv : ∀ i, i < n → (vals i).qx < 2 ^ 256 ∧ (vals i).qy < 2 ^ 256 ∧ (vals i).e < 2 ^ 256 ∧
      (vals i).r < 2 ^ 256 ∧ (vals i).s < 2 ^ 256 ∧ (vals i).v < 2) :
    ∀ i, i < n →
      ecrecover (vals i).e (vals i).r (vals i).s (vals i).v = some ((vals i).qx, (vals i).qy) ∧
        ecdsaVerify ((vals i).qx, (vals i).qy) (vals i).e (vals i).r (vals i).s = true := by
  intro i hi
  have hc : circuit.Holds (sblock circuit circuit.lgStride i input) :=
    Weierstrass.batch_sound inst n hn h hones i hi
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hv i hi
  have hl := hL i hi
  have word : ∀ (k x base : Nat), k < 5 → base = 1 + 256 * k →
      [(vals i).qx, (vals i).qy, (vals i).e, (vals i).r, (vals i).s].getD k 0 = x → x < 2 ^ 256 →
      bitsVal (sblock circuit circuit.lgStride i input) (slots base 256) = x := by
    intro k x base hk hb hx hlt
    refine bitsVal_of_bits hlt fun t ht => ?_
    have e := hl (256 * k + t) (by omega)
    rw [show 1 + (256 * k + t) = base + t by omega] at e
    rw [e]
    simp only [LinkVals.bit, show 256 * k + t < 1280 by omega, ↓reduceIte,
      show (256 * k + t) / 256 = k by omega, show (256 * k + t) % 256 = t by omega, hx]
  have hqx := word 0 _ 1 (by decide) rfl rfl b1
  have hqy := word 1 _ 257 (by decide) rfl rfl b2
  have he := word 2 _ 513 (by decide) rfl rfl b3
  have hr := word 3 _ 769 (by decide) rfl rfl b4
  have hs := word 4 _ 1025 (by decide) rfl rfl b5
  have hvv : (sblock circuit circuit.lgStride i input vSlot).val = (vals i).v := by
    have e := hl 1280 (by decide)
    rw [show vSlot = 1 + 1280 from rfl, e]
    simp only [LinkVals.bit, show ¬ (1280 < 1280) by decide, ↓reduceIte]
    rcases (by omega : (vals i).v = 0 ∨ (vals i).v = 1) with h0 | h0 <;> rw [h0] <;> rfl
  have := secp256k1Sidecar_ecrecover hG hc
  rw [show qxSlots = slots 1 256 from rfl, show qySlots = slots 257 256 from rfl,
    show eSlots = slots 513 256 from rfl, show rSlots = slots 769 256 from rfl,
    show sSlots = slots 1025 256 from rfl, hqx, hqy, he, hr, hs, hvv] at this
  exact this

end Main

/-! ## The artifact -/

/-- The bytes the prover loads (`dsig-v2/crates/dsig-sidecar/circuits/secp256k1_ecdsa.qcir`). -/
def artifact : ByteArray := encode circuit

#guard circuit.layers.length == 9
#guard circuit.layers.map (fun l => l.wires.length) == [6051, 3599, 3014, 2086, 1622, 1966, 1946, 1153, 1]
#guard circuit.stride 0 == inSize
#guard inSize == 1943
#guard circuit.lgStride 0 == 11
#guard circuit.linkRange == (1, 1281)
#guard decide circuit.WF
#guard artifact.size == 2388996
#guard fnv1a64 artifact == 13756847649785477454

end Dsig.Sidecar.Secp256k1
