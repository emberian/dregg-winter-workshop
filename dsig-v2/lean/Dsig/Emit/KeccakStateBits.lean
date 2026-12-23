import Dsig.Emit.SpongeBlocks
import Dsig.Emit.MlDsa.KeccakBits

/-! # `Dsig.Emit.KeccakStateBits` — `Keccak-p[1600, 12]` on the bits of a `KeccakState`

`stateBit` (`Dsig.Emit.SpongeBlocks`) reads the 25 lanes as 1600 bits; `MlDsa.roundB` is one round
as a function of 1600 bits. `stateBit_keccakRound` and `stateBit_keccakP12` say that
`Dsig.Emit.keccakRound` and `keccakP12` are `roundB` and twelve `roundB`s. With
`stateBit_xorRate` and `spongeWith_bytes` this is what a circuit over boolean wires needs in order
to be compared with `turboShake256List`.
-/

namespace Dsig.Emit

open Dsig.Emit.MlDsa (kn piSrc rhoSrc parB dB thB eB roundB bt bt_rotl64 laneBit ofBits
  ofBits_laneBit ofBits_congr keccakRho keccakRound_eq kC kD kA kB kE ofFn_get!
  laneBit_keccakRound_ofBits)

set_option autoImplicit false

/-- The round constants of `Keccak-p[1600, 12]`: the last twelve of `Keccak-f[1600]`. -/
def rc12 : List UInt64 :=
  [0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- `Keccak-p[1600, 12]` on bits: `roundB` with each constant of `rc12`. -/
def keccakP12Bits (f : Nat → Bool) : Nat → Bool :=
  rc12.foldl (fun acc rc => roundB acc rc) f

private theorem rotl64_emit_eq (x r : UInt64) :
    Dsig.Emit.rotl64 x r = Dsig.Emit.MlDsa.rotl64 x r := by
  unfold Dsig.Emit.rotl64 Dsig.Emit.MlDsa.rotl64
  by_cases h : r = 0 <;> simp [h]

private theorem bt_rotl64_emit (x r : UInt64) (hr : r.toNat < 64) (z : Nat) (hz : z < 64) :
    bt (Dsig.Emit.rotl64 x r) z = bt x ((z + 64 - r.toNat) % 64) := by
  rw [rotl64_emit_eq]
  exact bt_rotl64 x r hr z hz

private def ksToArray (s : KeccakState) : Array UInt64 :=
  #[s.a00, s.a01, s.a02, s.a03, s.a04,
    s.a05, s.a06, s.a07, s.a08, s.a09,
    s.a10, s.a11, s.a12, s.a13, s.a14,
    s.a15, s.a16, s.a17, s.a18, s.a19,
    s.a20, s.a21, s.a22, s.a23, s.a24]

private theorem ksToArray_size (s : KeccakState) : (ksToArray s).size = 25 := rfl

private theorem ksToArray_get (s : KeccakState) (l : Nat) (hl : l < 25) :
    (ksToArray s)[l]! = getLaneKs s l := by
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _
  | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
  | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
  | _ + 25, h => omega

private theorem ksToArray_getD (s : KeccakState) (l : Nat) (hl : l < 25) :
    (ksToArray s).getD l 0 = getLaneKs s l := by
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _
  | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
  | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
  | _ + 25, h => omega

private theorem laneBit_ksToArray (s : KeccakState) (n : Nat) (hn : n < 1600) :
    laneBit (ksToArray s) n = stateBit s n := by
  unfold laneBit stateBit
  rw [ksToArray_getD s (n / 64) (by omega)]
  rfl

private theorem ksToArray_ofBits (s : KeccakState) :
    ofBits (stateBit s) = ksToArray s := by
  have h1 := ofBits_laneBit (ksToArray s) (ksToArray_size s)
  rw [← h1]
  exact ofBits_congr _ _ (fun n hn => (laneBit_ksToArray s n hn).symm)

private theorem keccakRound_lane_eq (s : KeccakState) (rc : UInt64) (l : Nat) (hl : l < 25) :
    getLaneKs (Dsig.Emit.keccakRound s rc) l = (Dsig.Emit.MlDsa.keccakRound (ksToArray s) rc)[l]! := by
  rw [keccakRound_eq]
  let C := kC (ksToArray s)
  let D := kD C
  let A := kA (ksToArray s) D
  let B := kB A
  let E := kE B
  have hC : ∀ x < 5, C[x]! =
      getLaneKs s x ^^^ getLaneKs s (x + 5) ^^^ getLaneKs s (x + 10) ^^^
        getLaneKs s (x + 15) ^^^ getLaneKs s (x + 20) := by
    intro x hx
    change (kC (ksToArray s))[x]! = _
    unfold kC
    rw [ofFn_get! _ x hx]
    simp only [ksToArray_get s x (by omega), ksToArray_get s (x + 5) (by omega),
      ksToArray_get s (x + 10) (by omega), ksToArray_get s (x + 15) (by omega),
      ksToArray_get s (x + 20) (by omega)]
  have hD : ∀ x < 5, D[x]! = C[(x + 4) % 5]! ^^^ Dsig.Emit.rotl64 C[(x + 1) % 5]! 1 := by
    intro x hx
    change (kD C)[x]! = _
    unfold kD
    rw [ofFn_get! _ x hx, ← rotl64_emit_eq]
  have hA : ∀ j < 25, A[j]! = getLaneKs s j ^^^ D[j % 5]! := by
    intro j hj
    change (kA (ksToArray s) D)[j]! = _
    unfold kA
    rw [ofFn_get! _ j hj, ksToArray_get s j hj]
  have hB : ∀ i < 25, B[i]! = Dsig.Emit.rotl64 A[piSrc i]! (keccakRho[piSrc i]!) := by
    intro i hi
    change (kB A)[i]! = _
    unfold kB
    rw [ofFn_get! _ i hi]
    dsimp only
    rw [← rotl64_emit_eq]
    rfl
  have hE : ∀ i < 25, E[i]! =
      B[i]! ^^^ ((~~~ B[(i + 1) % 5 + 5 * (i / 5)]!) &&& B[(i + 2) % 5 + 5 * (i / 5)]!) := by
    intro i hi
    change (kE B)[i]! = _
    unfold kE
    rw [ofFn_get! _ i hi]
  have hSet : ∀ i < 25, (E.set! 0 (E[0]! ^^^ rc))[i]! = if i = 0 then E[0]! ^^^ rc else E[i]! := by
    intro i hi
    have hsz : E.size = 25 := Array.size_ofFn
    by_cases h0 : i = 0
    · subst h0; simp [Array.set!_eq_setIfInBounds, hsz]
    · simp [Array.set!_eq_setIfInBounds, hsz, hi, h0, Ne.symm h0]
  change getLaneKs (Dsig.Emit.keccakRound s rc) l = (E.set! 0 (E[0]! ^^^ rc))[l]!
  rw [hSet l hl]
  unfold Dsig.Emit.keccakRound
  dsimp only
  have hc0 : C[0]! = s.a00 ^^^ s.a05 ^^^ s.a10 ^^^ s.a15 ^^^ s.a20 := hC 0 (by decide)
  have hc1 : C[1]! = s.a01 ^^^ s.a06 ^^^ s.a11 ^^^ s.a16 ^^^ s.a21 := hC 1 (by decide)
  have hc2 : C[2]! = s.a02 ^^^ s.a07 ^^^ s.a12 ^^^ s.a17 ^^^ s.a22 := hC 2 (by decide)
  have hc3 : C[3]! = s.a03 ^^^ s.a08 ^^^ s.a13 ^^^ s.a18 ^^^ s.a23 := hC 3 (by decide)
  have hc4 : C[4]! = s.a04 ^^^ s.a09 ^^^ s.a14 ^^^ s.a19 ^^^ s.a24 := hC 4 (by decide)
  have hd0 : D[0]! = C[4]! ^^^ Dsig.Emit.rotl64 C[1]! 1 := hD 0 (by decide)
  have hd1 : D[1]! = C[0]! ^^^ Dsig.Emit.rotl64 C[2]! 1 := hD 1 (by decide)
  have hd2 : D[2]! = C[1]! ^^^ Dsig.Emit.rotl64 C[3]! 1 := hD 2 (by decide)
  have hd3 : D[3]! = C[2]! ^^^ Dsig.Emit.rotl64 C[4]! 1 := hD 3 (by decide)
  have hd4 : D[4]! = C[3]! ^^^ Dsig.Emit.rotl64 C[0]! 1 := hD 4 (by decide)
  rw [hc4, hc1] at hd0; rw [hc0, hc2] at hd1; rw [hc1, hc3] at hd2; rw [hc2, hc4] at hd3; rw [hc3, hc0] at hd4
  have ha : ∀ j < 25, A[j]! = getLaneKs s j ^^^ D[j % 5]! := hA
  have hb00 : B[0]! = s.a00 ^^^ D[0]! := by rw [hB 0 (by decide)]; simp only [piSrc, keccakRho]; exact ha 0 (by decide)
  have hb01 : B[1]! = Dsig.Emit.rotl64 (s.a06 ^^^ D[1]!) 44 := by rw [hB 1 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 6 (by decide)]; rfl
  have hb02 : B[2]! = Dsig.Emit.rotl64 (s.a12 ^^^ D[2]!) 43 := by rw [hB 2 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 12 (by decide)]; rfl
  have hb03 : B[3]! = Dsig.Emit.rotl64 (s.a18 ^^^ D[3]!) 21 := by rw [hB 3 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 18 (by decide)]; rfl
  have hb04 : B[4]! = Dsig.Emit.rotl64 (s.a24 ^^^ D[4]!) 14 := by rw [hB 4 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 24 (by decide)]; rfl
  have hb05 : B[5]! = Dsig.Emit.rotl64 (s.a03 ^^^ D[3]!) 28 := by rw [hB 5 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 3 (by decide)]; rfl
  have hb06 : B[6]! = Dsig.Emit.rotl64 (s.a09 ^^^ D[4]!) 20 := by rw [hB 6 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 9 (by decide)]; rfl
  have hb07 : B[7]! = Dsig.Emit.rotl64 (s.a10 ^^^ D[0]!) 3 := by rw [hB 7 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 10 (by decide)]; rfl
  have hb08 : B[8]! = Dsig.Emit.rotl64 (s.a16 ^^^ D[1]!) 45 := by rw [hB 8 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 16 (by decide)]; rfl
  have hb09 : B[9]! = Dsig.Emit.rotl64 (s.a22 ^^^ D[2]!) 61 := by rw [hB 9 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 22 (by decide)]; rfl
  have hb10 : B[10]! = Dsig.Emit.rotl64 (s.a01 ^^^ D[1]!) 1 := by rw [hB 10 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 1 (by decide)]; rfl
  have hb11 : B[11]! = Dsig.Emit.rotl64 (s.a07 ^^^ D[2]!) 6 := by rw [hB 11 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 7 (by decide)]; rfl
  have hb12 : B[12]! = Dsig.Emit.rotl64 (s.a13 ^^^ D[3]!) 25 := by rw [hB 12 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 13 (by decide)]; rfl
  have hb13 : B[13]! = Dsig.Emit.rotl64 (s.a19 ^^^ D[4]!) 8 := by rw [hB 13 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 19 (by decide)]; rfl
  have hb14 : B[14]! = Dsig.Emit.rotl64 (s.a20 ^^^ D[0]!) 18 := by rw [hB 14 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 20 (by decide)]; rfl
  have hb15 : B[15]! = Dsig.Emit.rotl64 (s.a04 ^^^ D[4]!) 27 := by rw [hB 15 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 4 (by decide)]; rfl
  have hb16 : B[16]! = Dsig.Emit.rotl64 (s.a05 ^^^ D[0]!) 36 := by rw [hB 16 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 5 (by decide)]; rfl
  have hb17 : B[17]! = Dsig.Emit.rotl64 (s.a11 ^^^ D[1]!) 10 := by rw [hB 17 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 11 (by decide)]; rfl
  have hb18 : B[18]! = Dsig.Emit.rotl64 (s.a17 ^^^ D[2]!) 15 := by rw [hB 18 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 17 (by decide)]; rfl
  have hb19 : B[19]! = Dsig.Emit.rotl64 (s.a23 ^^^ D[3]!) 56 := by rw [hB 19 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 23 (by decide)]; rfl
  have hb20 : B[20]! = Dsig.Emit.rotl64 (s.a02 ^^^ D[2]!) 62 := by rw [hB 20 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 2 (by decide)]; rfl
  have hb21 : B[21]! = Dsig.Emit.rotl64 (s.a08 ^^^ D[3]!) 55 := by rw [hB 21 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 8 (by decide)]; rfl
  have hb22 : B[22]! = Dsig.Emit.rotl64 (s.a14 ^^^ D[4]!) 39 := by rw [hB 22 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 14 (by decide)]; rfl
  have hb23 : B[23]! = Dsig.Emit.rotl64 (s.a15 ^^^ D[0]!) 41 := by rw [hB 23 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 15 (by decide)]; rfl
  have hb24 : B[24]! = Dsig.Emit.rotl64 (s.a21 ^^^ D[1]!) 2 := by rw [hB 24 (by decide)]; simp only [piSrc, keccakRho]; rw [ha 21 (by decide)]; rfl
  match l, hl with
  | 0, _ => simp only [↓reduceIte, getLaneKs, hE 0 (by decide), hb00, hb01, hb02, hd0, hd1, hd2]
  | 1, _ => simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 1 (by decide), hb01, hb02, hb03, hd1, hd2, hd3]
  | 2, _ => simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 2 (by decide), hb02, hb03, hb04, hd2, hd3, hd4]
  | 3, _ => simp only [show (3 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 3 (by decide), hb03, hb04, hb00, hd3, hd4, hd0]
  | 4, _ => simp only [show (4 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 4 (by decide), hb04, hb00, hb01, hd4, hd0, hd1]
  | 5, _ => simp only [show (5 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 5 (by decide), hb05, hb06, hb07, hd3, hd4, hd0]
  | 6, _ => simp only [show (6 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 6 (by decide), hb06, hb07, hb08, hd4, hd0, hd1]
  | 7, _ => simp only [show (7 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 7 (by decide), hb07, hb08, hb09, hd0, hd1, hd2]
  | 8, _ => simp only [show (8 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 8 (by decide), hb08, hb09, hb05, hd1, hd2, hd3]
  | 9, _ => simp only [show (9 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 9 (by decide), hb09, hb05, hb06, hd2, hd3, hd4]
  | 10, _ => simp only [show (10 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 10 (by decide), hb10, hb11, hb12, hd1, hd2, hd3]
  | 11, _ => simp only [show (11 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 11 (by decide), hb11, hb12, hb13, hd2, hd3, hd4]
  | 12, _ => simp only [show (12 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 12 (by decide), hb12, hb13, hb14, hd3, hd4, hd0]
  | 13, _ => simp only [show (13 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 13 (by decide), hb13, hb14, hb10, hd4, hd0, hd1]
  | 14, _ => simp only [show (14 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 14 (by decide), hb14, hb10, hb11, hd0, hd1, hd2]
  | 15, _ => simp only [show (15 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 15 (by decide), hb15, hb16, hb17, hd4, hd0, hd1]
  | 16, _ => simp only [show (16 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 16 (by decide), hb16, hb17, hb18, hd0, hd1, hd2]
  | 17, _ => simp only [show (17 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 17 (by decide), hb17, hb18, hb19, hd1, hd2, hd3]
  | 18, _ => simp only [show (18 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 18 (by decide), hb18, hb19, hb15, hd2, hd3, hd4]
  | 19, _ => simp only [show (19 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 19 (by decide), hb19, hb15, hb16, hd3, hd4, hd0]
  | 20, _ => simp only [show (20 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 20 (by decide), hb20, hb21, hb22, hd2, hd3, hd4]
  | 21, _ => simp only [show (21 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 21 (by decide), hb21, hb22, hb23, hd3, hd4, hd0]
  | 22, _ => simp only [show (22 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 22 (by decide), hb22, hb23, hb24, hd4, hd0, hd1]
  | 23, _ => simp only [show (23 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 23 (by decide), hb23, hb24, hb20, hd0, hd1, hd2]
  | 24, _ => simp only [show (24 : Nat) ≠ 0 by decide, ↓reduceIte, getLaneKs, hE 24 (by decide), hb24, hb20, hb21, hd1, hd2, hd3]
  | _ + 25, h => omega

theorem stateBit_keccakRound (s : KeccakState) (rc : UInt64) (n : Nat) (hn : n < 1600) :
    stateBit (Dsig.Emit.keccakRound s rc) n = roundB (stateBit s) rc n := by
  unfold stateBit
  rw [keccakRound_lane_eq s rc (n / 64) (by omega), ← ksToArray_ofBits s, Array.getElem!_eq_getD]
  exact laneBit_keccakRound_ofBits (stateBit s) rc n hn

theorem roundB_congr {f g : Nat → Bool} (h : ∀ n < 1600, f n = g n) (rc : UInt64)
    (n : Nat) (hn : n < 1600) : roundB f rc n = roundB g rc n := by
  have hPar : ∀ x z, x < 5 → z < 64 → parB f x z = parB g x z := by
    intro x z hx hz
    unfold parB kn
    rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]
  have hD : ∀ x z, x < 5 → z < 64 → dB f x z = dB g x z := by
    intro x z hx hz
    unfold dB
    rw [hPar _ _ (by omega) hz, hPar _ _ (by omega) (by omega)]
  have hTh : ∀ l z, l < 25 → z < 64 → thB f l z = thB g l z := by
    intro l z hl hz
    unfold thB kn
    rw [h _ (by omega), hD _ _ (by omega) hz]
  have hE : ∀ i z, i < 25 → z < 64 → eB f i z = eB g i z := by
    intro i z hi hz
    unfold eB
    have hp : piSrc i < 25 := by unfold piSrc; omega
    have hr : rhoSrc (piSrc i) z < 64 := by unfold rhoSrc; omega
    exact hTh _ _ hp hr
  unfold roundB
  dsimp only
  have hi : n / 64 < 25 := by omega
  have hz : n % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [hE _ _ hi hz, hE _ _ (by omega) hz, hE _ _ (by omega) hz]

theorem stateBit_keccakP12 (s : KeccakState) (n : Nat) (hn : n < 1600) :
    stateBit (keccakP12 s) n = keccakP12Bits (stateBit s) n := by
  unfold keccakP12 keccakP12Bits rc12
  simp only [List.foldl_cons, List.foldl_nil]
  have step : ∀ (st : KeccakState) (rc : UInt64) (f : Nat → Bool),
      (∀ m < 1600, stateBit st m = f m) →
      ∀ m < 1600, stateBit (Dsig.Emit.keccakRound st rc) m = roundB f rc m := fun st rc f hf m hm =>
    (stateBit_keccakRound st rc m hm).trans (roundB_congr hf rc m hm)
  have h1 := step s 0x000000008000808B (stateBit s) (fun _ _ => rfl)
  have h2 := step _ 0x800000000000008B _ h1
  have h3 := step _ 0x8000000000008089 _ h2
  have h4 := step _ 0x8000000000008003 _ h3
  have h5 := step _ 0x8000000000008002 _ h4
  have h6 := step _ 0x8000000000000080 _ h5
  have h7 := step _ 0x000000000000800A _ h6
  have h8 := step _ 0x800000008000000A _ h7
  have h9 := step _ 0x8000000080008081 _ h8
  have h10 := step _ 0x8000000000008080 _ h9
  have h11 := step _ 0x0000000080000001 _ h10
  exact step _ 0x8000000080008008 _ h11 n hn

theorem foldl_roundB_congr :
    ∀ (rcs : List UInt64) {f g : Nat → Bool}, (∀ n < 1600, f n = g n) →
      ∀ n < 1600, rcs.foldl (fun acc rc => roundB acc rc) f n =
        rcs.foldl (fun acc rc => roundB acc rc) g n
  | [], _, _, h, n, hn => h n hn
  | rc :: rest, _, _, h, n, hn => foldl_roundB_congr rest (fun m hm => roundB_congr h rc m hm) n hn

theorem keccakP12Bits_congr {f g : Nat → Bool} (h : ∀ n < 1600, f n = g n) (n : Nat) (hn : n < 1600) :
    keccakP12Bits f n = keccakP12Bits g n := foldl_roundB_congr rc12 h n hn

end Dsig.Emit
