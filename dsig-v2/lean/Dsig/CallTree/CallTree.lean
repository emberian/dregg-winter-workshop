import Dsig.Emit.Relations
import Dsig.Automata.DcborTreeAut
import Dsig.Ir.LogUpBridge
import Dsig.Emit.TurboShake
import Dsig.Emit.MlDsa.KeccakBits
import Dsig.Tactics.StdAxioms

/-! # `Dsig.CallTree.CallTree` — Descriptors of the three-hop agentic call tree

Two Lean-emitted descriptors cover Hops 1 and 2. Hop 3 is deterministic: the verifier recomputes
its outbound request from a closed template and compares the signed request byte for byte.

0. **Salted `TurboSHAKE256` segment commitment (`zkSegmentCommit`)**: every committed segment `bs`
   (length `L ≥ 1`, bytes `< 256`) is committed with a 32-byte (`256`-bit) blinding salt via RFC
   9861 `TurboSHAKE256(salt ‖ bs, 0x2A)[0..32]` (`Keccak-p[1600, 12]`, rate `136` bytes). Hop 1
   proves this commitment 100% in-circuit for every redacted span via the z-sliced `kblk` (`512`
   rows) and `kf` (`4096` rows, `5` permutations × `12` rounds × `64` z-slices) tables and
   `seg_bits` / `kblk_chain` / `kblk_in` / `kblk_out` / `kf_chain` / `kf_cprev` / `kf_rho` buses
   (`zkSegmentBinding_sound`), with `keccakCalls := []` so hiding-mode `verify_zk_closed` checks
   everything with zero external coprocessor obligations.

1. **Hop 1, `calltree_json`**: byte-class JSON `DetVpa` (`callTreeJsonVpaSpec`) with call-epoch
   stack tags, redaction confinement, a 256-row verified `(byte, callTreeByteClass byte)` lookup
   table (`bclass`), and in-circuit `TurboSHAKE256` commitment binding of every redacted span's raw
   bytes (`callTreeJson_sound`, `callTreeJson_commit_sound`).
   `falsifier_json_substituted_redacted_span_rejected` shows that a quote-injection span has no
   satisfying witness under any salt, and substituting benign bytes cannot match its commitment.

2. **Hop 2, `calltree_policy`** (`compileCborTreeAutDescriptor zkPolicyAut 5 5`): the policy
   manifest schema as a bottom-up hedge automaton over `Dcbor.Cbor` (`callTreePolicy_sat_iff`).
   Since Hop 2 has zero private segments, the receipt verifier evaluates `zkPolicyAut`
   deterministically on the public canonical dCBOR bytes rather than carrying a ZK proof.
-/
namespace Dsig.CallTree

open Dsig.Piop
open Dsig.Ir
open Dsig.Emit
open Dsig.Emit.MlDsa
open Dsig.Automata

set_option autoImplicit false

/-! ## 0. Shared hiding `TurboSHAKE256` segment commitment & z-sliced `Keccak-p[1600, 12]` PIOP -/

private def b2n (b : Bool) : Nat := if b then 1 else 0

/-- RFC 9861 `TurboSHAKE256` domain separation byte used throughout `dsig-calltree`. -/
def zkCallTreeDomain : UInt8 := 0x2A

/-- Blinding salt byte length (`256` bits). -/
def zkSegSaltBytes : Nat := 32

/-- Commitment digest byte length (`256` bits). -/
def zkSegCommitBytes : Nat := 32

/-- Sponge rate in bytes (`136` bytes = `17` `u64` lanes). -/
def zkSegRate : Nat := 136

/-- Maximum `Keccak-p[1600, 12]` permutations across all redacted spans in Hop 1 (`5` blocks). -/
def zkSegMaxPerms : Nat := 5

/-- Log row count of `kblk` (`512` rows; first `5 * 64 = 320` rows are live). -/
def zkKblkLogRows : Nat := 9
def zkKblkRows : Nat := 1 <<< zkKblkLogRows
def zkKblkLive : Nat := zkSegMaxPerms * 64

/-- Log row count of `kf` (`4096` rows; first `5 * 12 * 64 = 3840` rows are live). -/
def zkKfLogRows : Nat := 12
def zkKfRows : Nat := 1 <<< zkKfLogRows
def zkKfLive : Nat := zkSegMaxPerms * 12 * 64

/-- Number of `136`-byte `TurboSHAKE256` absorption blocks for `salt (32 B) ‖ bs (len B)`. -/
def zkSegNumBlocks (len : Nat) : Nat :=
  (zkSegSaltBytes + len) / zkSegRate + 1

/-- Last 12 round constants of `Keccak-f[1600]` (`Keccak-p[1600, 12]`). -/
def zkRc12 : List UInt64 :=
  [0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- RFC 9861 padding byte at byte offset `pos < 136` of block `b` for a message of total byte
    length `totalLen` (`salt ‖ bs`). Handles `pos == 135` coinciding with `136 * b + pos == totalLen`
    (`0x2A ^^^ 0x80 = 0xAA`). -/
def zkPadByte (totalLen b pos : Nat) : UInt8 :=
  (if 136 * b + pos == totalLen then zkCallTreeDomain else 0) ^^^
  (if pos == 135 then 0x80 else 0)

/-- Hiding + binding 256-bit `TurboSHAKE256` commitment to raw segment bytes `bs` blinded with a
    32-byte salt `salt`: `TurboSHAKE256(salt ‖ bs, 0x2A)[0..32]`. -/
def zkSegmentCommit (bs : List Nat) (salt : List Nat) : List Nat :=
  (turboShake256List ((salt ++ bs).map UInt8.ofNat) zkCallTreeDomain zkSegCommitBytes).map UInt8.toNat

/-! ### Bit-level equivalence between `Dsig.Emit.keccakP12` and `KeccakBits.roundB` -/

section KeccakBitBridge

/-- Bit `n = 64 * l + z` of a `KeccakState`. -/
def ksBit (s : KeccakState) (n : Nat) : Bool :=
  (getLaneKs s (n / 64)).toBitVec.getLsbD (n % 64)

/-- 12 rounds of bit-level `roundB` (`Keccak-p[1600, 12]`). -/
def keccakP12Bits (f : Nat → Bool) : Nat → Bool :=
  zkRc12.foldl (fun acc rc => roundB acc rc) f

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
    laneBit (ksToArray s) n = ksBit s n := by
  unfold laneBit ksBit
  rw [ksToArray_getD s (n / 64) (by omega)]
  rfl

private theorem ksToArray_ofBits (s : KeccakState) :
    ofBits (ksBit s) = ksToArray s := by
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
    · subst h0; simp [Array.getElem!_eq_getD, Array.getD, Array.set!_eq_setIfInBounds, hsz]
    · simp [Array.getElem!_eq_getD, Array.getD, Array.set!_eq_setIfInBounds, hsz, hi, h0, Ne.symm h0]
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
  have hRot0 : ∀ x : UInt64, Dsig.Emit.rotl64 x 0 = x := fun x => by simp [Dsig.Emit.rotl64]
  have hb00 : B[0]! = s.a00 ^^^ D[0]! := by rw [hB 0 (by decide)]; simp only [piSrc, keccakRho, hRot0]; exact ha 0 (by decide)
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

theorem ksBit_keccakRound (s : KeccakState) (rc : UInt64) (n : Nat) (hn : n < 1600) :
    ksBit (Dsig.Emit.keccakRound s rc) n = roundB (ksBit s) rc n := by
  unfold ksBit
  rw [keccakRound_lane_eq s rc (n / 64) (by omega), ← ksToArray_ofBits s, Array.getElem!_eq_getD]
  exact laneBit_keccakRound_ofBits (ksBit s) rc n hn

private theorem roundB_congr {f g : Nat → Bool} (h : ∀ n < 1600, f n = g n) (rc : UInt64)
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

theorem ksBit_keccakP12 (s : KeccakState) (n : Nat) (hn : n < 1600) :
    ksBit (Dsig.Emit.keccakP12 s) n = keccakP12Bits (ksBit s) n := by
  unfold Dsig.Emit.keccakP12 keccakP12Bits zkRc12
  simp only [List.foldl_cons, List.foldl_nil]
  have step : ∀ (st : KeccakState) (rc : UInt64) (f : Nat → Bool),
      (∀ m < 1600, ksBit st m = f m) →
      ∀ m < 1600, ksBit (Dsig.Emit.keccakRound st rc) m = roundB f rc m := fun st rc f hf m hm =>
    (ksBit_keccakRound st rc m hm).trans (roundB_congr hf rc m hm)
  have h1 := step s 0x000000008000808B (ksBit s) (fun _ _ => rfl)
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

/-- XOR a single 136-byte block `blk` (as a function `pos → UInt8`) into `s`. -/
def xorBlockKs (s : KeccakState) (blk : Nat → UInt8) : KeccakState :=
  (List.range zkSegRate).foldl (fun acc pos => xorByteKs acc pos (blk pos)) s

private theorem getLaneKs_xorLaneKs (s : KeccakState) (lane l : Nat) (v : UInt64)
    (hlane : lane < 25) (hl : l < 25) :
    getLaneKs (xorLaneKs s lane v) l = if l = lane then getLaneKs s l ^^^ v else getLaneKs s l := by
  match lane, hlane with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _
  | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
  | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ =>
    match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _
    | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
    | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
    | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
    | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
    | _ + 25, h => omega
  | _ + 25, h => omega

private theorem ksBit_xorByteKs (s : KeccakState) (pos : Nat) (hpos : pos < 136) (b : UInt8)
    (l z : Nat) (hl : l < 25) (hz : z < 64) :
    ksBit (xorByteKs s pos b) (64 * l + z) =
      if l = pos / 8 ∧ z / 8 = pos % 8 then ksBit s (64 * l + z) ^^ b.toNat.testBit (z % 8)
      else ksBit s (64 * l + z) := by
  unfold ksBit xorByteKs
  have hDiv : (64 * l + z) / 64 = l := by omega
  have hMod : (64 * l + z) % 64 = z := by omega
  rw [hDiv, hMod, getLaneKs_xorLaneKs s (pos / 8) l _ (by omega) hl]
  by_cases hlEq : l = pos / 8
  · subst hlEq
    simp only [↓reduceIte, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
    have hShLt : ((pos % 8) * 8).toUInt64.toNat = (pos % 8) * 8 := by
      have : (pos % 8) * 8 < 2 ^ 64 := by omega
      simp [Nat.mod_eq_of_lt this]
    have hSh64 : ((pos % 8) * 8).toUInt64.toNat < 64 := by rw [hShLt]; omega
    have hShBit : (b.toUInt64 <<< ((pos % 8) * 8).toUInt64).toBitVec.getLsbD z =
        if z / 8 = pos % 8 then b.toNat.testBit (z % 8) else false := by
      rw [toBitVec_shl64 _ _ hSh64, BitVec.getLsbD_shiftLeft, hShLt]
      by_cases hIn : z / 8 = pos % 8
      · have hge : (pos % 8) * 8 ≤ z := by omega
        have hSub : z - (pos % 8) * 8 = z % 8 := by omega
        simp only [hIn, ↓reduceIte, decide_eq_true_eq, hz, Bool.true_and,
          decide_eq_false_iff_not.mpr (Nat.not_lt.mpr hge), Bool.not_false, Bool.true_and, hSub]
        show b.toUInt64.toNat.testBit (z % 8) = b.toNat.testBit (z % 8)
        simp
      · simp only [hIn, ↓reduceIte]
        by_cases hlt : z < (pos % 8) * 8
        · simp [hlt]
        · have hbig : 8 ≤ z - (pos % 8) * 8 := by omega
          simp only [decide_eq_true_eq, hz, Bool.true_and, decide_eq_false_iff_not.mpr hlt,
            Bool.not_false, Bool.true_and]
          show b.toUInt64.toNat.testBit (z - (pos % 8) * 8) = false
          have hblt : b.toUInt64.toNat < 2 ^ 8 := by
            have := b.toBitVec.isLt
            simpa using this
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hblt (Nat.pow_le_pow_right (by decide) hbig))
    rw [hShBit]
    by_cases hIn : z / 8 = pos % 8 <;> simp [hIn]
  · simp [hlEq]

private theorem ksBit_xorBlockKs_range (s : KeccakState) (blk : Nat → UInt8) :
    ∀ (m : Nat), m ≤ 136 → ∀ l < 25, ∀ z < 64,
      ksBit ((List.range m).foldl (fun acc pos => xorByteKs acc pos (blk pos)) s) (64 * l + z) =
        if 8 * l + z / 8 < m then ksBit s (64 * l + z) ^^ (blk (8 * l + z / 8)).toNat.testBit (z % 8)
        else ksBit s (64 * l + z)
  | 0, _, l, _, z, _ => by simp
  | m + 1, hm, l, hl, z, hz => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ksBit_xorByteKs _ m (by omega) (blk m) l z hl hz,
      ksBit_xorBlockKs_range s blk m (by omega) l hl z hz]
    by_cases heq : 8 * l + z / 8 = m
    · have h1 : l = m / 8 ∧ z / 8 = m % 8 := by omega
      have h2 : ¬ (8 * l + z / 8 < m) := by omega
      have h3 : 8 * l + z / 8 < m + 1 := by omega
      rw [ite_cond_eq_true _ _ (eq_true h1), ite_cond_eq_false _ _ (eq_false h2),
          ite_cond_eq_true _ _ (eq_true h3), heq]
    · have h1 : ¬ (l = m / 8 ∧ z / 8 = m % 8) := by omega
      have hlt : (8 * l + z / 8 < m) ↔ (8 * l + z / 8 < m + 1) := by omega
      simp only [h1, ↓reduceIte, hlt]

theorem ksBit_xorBlockKs (s : KeccakState) (blk : Nat → UInt8) (l z : Nat) (hl : l < 25) (hz : z < 64) :
    ksBit (xorBlockKs s blk) (64 * l + z) =
      if l < 17 then ksBit s (64 * l + z) ^^ (blk (8 * l + z / 8)).toNat.testBit (z % 8)
      else ksBit s (64 * l + z) := by
  unfold xorBlockKs zkSegRate
  rw [ksBit_xorBlockKs_range s blk 136 (Nat.le_refl _) l hl z hz]
  have hiff : (8 * l + z / 8 < 136) ↔ l < 17 := by omega
  simp only [hiff]

private theorem ks_ext_bit (s₁ s₂ : KeccakState) (h : ∀ n < 1600, ksBit s₁ n = ksBit s₂ n) : s₁ = s₂ := by
  have hLane : ∀ l < 25, getLaneKs s₁ l = getLaneKs s₂ l := by
    intro l hl
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    have hn := h (64 * l + z) (by omega)
    unfold ksBit at hn
    rwa [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega] at hn
  cases s₁; cases s₂
  have h0 := hLane 0 (by decide); have h1 := hLane 1 (by decide); have h2 := hLane 2 (by decide)
  have h3 := hLane 3 (by decide); have h4 := hLane 4 (by decide); have h5 := hLane 5 (by decide)
  have h6 := hLane 6 (by decide); have h7 := hLane 7 (by decide); have h8 := hLane 8 (by decide)
  have h9 := hLane 9 (by decide); have h10 := hLane 10 (by decide); have h11 := hLane 11 (by decide)
  have h12 := hLane 12 (by decide); have h13 := hLane 13 (by decide); have h14 := hLane 14 (by decide)
  have h15 := hLane 15 (by decide); have h16 := hLane 16 (by decide); have h17 := hLane 17 (by decide)
  have h18 := hLane 18 (by decide); have h19 := hLane 19 (by decide); have h20 := hLane 20 (by decide)
  have h21 := hLane 21 (by decide); have h22 := hLane 22 (by decide); have h23 := hLane 23 (by decide)
  have h24 := hLane 24 (by decide)
  simp only [getLaneKs] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  subst_vars; rfl

/-- Absorb byte list `xs` in `136`-byte blocks with RFC 9861 `TurboSHAKE256` padding using
    `xorBlockKs`, proved equal to `absorbByteList` + padding in `turboShake256List`. -/
def blockSpongeFinal (msg : List UInt8) (domain : UInt8) : KeccakState :=
  let nBlks := msg.length / 136 + 1
  (List.range nBlks).foldl (fun st b =>
    let blk : Nat → UInt8 := fun pos =>
      let gPos := 136 * b + pos
      if gPos < msg.length then msg.getD gPos 0
      else (if gPos == msg.length then domain else 0) ^^^ (if pos == 135 then 0x80 else 0)
    Dsig.Emit.keccakP12 (xorBlockKs st blk)) {}

private theorem xorByteKs_zero (s : KeccakState) (pos : Nat) (hpos : pos < 136) :
    xorByteKs s pos 0 = s := by
  apply ks_ext_bit
  intro n hn
  have := ksBit_xorByteKs s pos hpos 0 (n / 64) (n % 64) (by omega) (Nat.mod_lt _ (by decide))
  rw [show 64 * (n / 64) + n % 64 = n by omega] at this
  rw [this]
  split <;> simp

private theorem xorByteKs_xor (s : KeccakState) (pos : Nat) (hpos : pos < 136) (a b : UInt8) :
    xorByteKs (xorByteKs s pos a) pos b = xorByteKs s pos (a ^^^ b) := by
  apply ks_ext_bit
  intro n hn
  have h1 := ksBit_xorByteKs (xorByteKs s pos a) pos hpos b (n / 64) (n % 64) (by omega) (Nat.mod_lt _ (by decide))
  have h2 := ksBit_xorByteKs s pos hpos a (n / 64) (n % 64) (by omega) (Nat.mod_lt _ (by decide))
  have h3 := ksBit_xorByteKs s pos hpos (a ^^^ b) (n / 64) (n % 64) (by omega) (Nat.mod_lt _ (by decide))
  rw [show 64 * (n / 64) + n % 64 = n by omega] at h1 h2 h3
  rw [h1, h2, h3]
  split
  · have hx : (a ^^^ b).toNat.testBit (n % 64 % 8) = (a.toNat.testBit (n % 64 % 8) ^^ b.toNat.testBit (n % 64 % 8)) := by
      show (a ^^^ b).toBitVec.getLsbD (n % 64 % 8) = (a.toBitVec.getLsbD (n % 64 % 8) ^^ b.toBitVec.getLsbD (n % 64 % 8))
      rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor]
    rw [hx, Bool.xor_assoc]
  · rfl

private theorem absorbByteList_lt_rate :
    ∀ (xs : List UInt8) (st : KeccakState) (pos : Nat), pos + xs.length < 136 →
      absorbByteList xs st pos =
        ((List.range xs.length).foldl (fun acc j => xorByteKs acc (pos + j) (xs.getD j 0)) st,
         pos + xs.length)
  | [], st, pos, _ => by simp [absorbByteList]
  | x :: xs, st, pos, hlt => by
    simp only [List.length_cons] at hlt ⊢
    unfold absorbByteList keccakRate
    dsimp only
    have hne : (pos + 1 == 136) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [absorbByteList_lt_rate xs (xorByteKs st pos x) (pos + 1) (by omega)]
    refine Prod.ext ?_ (by omega)
    have hRange : List.range (xs.length + 1) = 0 :: (List.range xs.length).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hRange, List.foldl_cons, List.foldl_map]
    simp only [Nat.add_zero, List.getD_cons_zero]
    have hCon : ∀ (l : List Nat) (acc : KeccakState),
        l.foldl (fun a j => xorByteKs a (pos + 1 + j) (xs.getD j 0)) acc =
        l.foldl (fun a j => xorByteKs a (pos + (j + 1)) ((x :: xs).getD (j + 1) 0)) acc := by
      intro l acc
      induction l generalizing acc with
      | nil => rfl
      | cons j js ih =>
        simp only [List.foldl_cons, List.getD_cons_succ, show pos + 1 + j = pos + (j + 1) by omega]
        exact ih _
    exact hCon (List.range xs.length) (xorByteKs st pos x)

private theorem absorbByteList_full_block (xs : List UInt8) (st : KeccakState) (hLen : 136 ≤ xs.length) :
    absorbByteList xs st 0 =
      absorbByteList (xs.drop 136)
        (Dsig.Emit.keccakP12 (xorBlockKs st (fun pos => xs.getD pos 0))) 0 := by
  have hStep : ∀ (k : Nat) (rem : List UInt8) (acc : KeccakState),
      k < 136 → 136 - k ≤ rem.length →
      absorbByteList rem acc k =
        absorbByteList (rem.drop (136 - k))
          (Dsig.Emit.keccakP12 ((List.range (136 - k)).foldl
            (fun a j => xorByteKs a (k + j) (rem.getD j 0)) acc)) 0 := by
    intro k
    induction hRem : (136 - k) generalizing k with
    | zero => intro _ _ hk _; omega
    | succ d ih =>
      intro rem acc hk hlen
      cases rem with
      | nil => simp at hlen
      | cons b bs =>
        have hStep1 : absorbByteList (b :: bs) acc k =
            if k + 1 == 136 then absorbByteList bs (Dsig.Emit.keccakP12 (xorByteKs acc k b)) 0
            else absorbByteList bs (xorByteKs acc k b) (k + 1) := rfl
        rw [hStep1]
        by_cases hd : d = 0
        · subst hd
          have hk135 : k = 135 := by omega
          subst hk135
          simp [List.range_one]
        · have hne : (k + 1 == 136) = false := beq_eq_false_iff_ne.mpr (by omega)
          rw [hne]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hSub := ih (k + 1) (by omega) bs (xorByteKs acc k b) (by omega) (by simp at hlen; omega)
          rw [hSub]
          have hDrop : (b :: bs).drop (d + 1) = bs.drop d := rfl
          rw [hDrop]
          congr 2
          rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
          simp only [Nat.add_zero, List.getD_cons_zero]
          have hCon : ∀ (l : List Nat) (a : KeccakState),
              l.foldl (fun a j => xorByteKs a (k + 1 + j) (bs.getD j 0)) a =
              l.foldl (fun a j => xorByteKs a (k + (j + 1)) ((b :: bs).getD (j + 1) 0)) a := by
            intro l a
            induction l generalizing a with
            | nil => rfl
            | cons j js ih2 =>
              simp only [List.foldl_cons, List.getD_cons_succ, show k + 1 + j = k + (j + 1) by omega]
              exact ih2 _
          exact hCon (List.range d) (xorByteKs acc k b)
  simpa [xorBlockKs, zkSegRate] using hStep 0 xs st (by decide) hLen

private theorem xorBlockKs_pad_last (st : KeccakState) (rem : List UInt8) (hLen : rem.length < 136) (domain : UInt8) :
    xorByteKs (xorByteKs ((List.range rem.length).foldl (fun acc j => xorByteKs acc j (rem.getD j 0)) st) rem.length domain) 135 0x80 =
      xorBlockKs st (fun pos =>
        if pos < rem.length then rem.getD pos 0
        else (if pos == rem.length then domain else 0) ^^^ (if pos == 135 then 0x80 else 0)) := by
  apply ks_ext_bit
  intro n hn
  let l := n / 64
  let z := n % 64
  have hl : l < 25 := by omega
  have hz : z < 64 := Nat.mod_lt _ (by decide)
  have hne : 64 * l + z = n := by omega
  rw [← hne]
  rw [ksBit_xorByteKs _ 135 (by decide) 0x80 l z hl hz,
      ksBit_xorByteKs _ rem.length hLen domain l z hl hz,
      ksBit_xorBlockKs_range st (fun j => rem.getD j 0) rem.length (by omega) l hl z hz,
      ksBit_xorBlockKs st _ l z hl hz]
  by_cases hl17 : l < 17
  · simp only [hl17, ↓reduceIte]
    let p := 8 * l + z / 8
    have h135 : (l = 135 / 8 ∧ z / 8 = 135 % 8) ↔ p = 135 := by omega
    have hrem : (l = rem.length / 8 ∧ z / 8 = rem.length % 8) ↔ p = rem.length := by omega
    by_cases hlt : p < rem.length
    · have hne1 : ¬ (l = 135 / 8 ∧ z / 8 = 135 % 8) := by rw [h135]; omega
      have hne2 : ¬ (l = rem.length / 8 ∧ z / 8 = rem.length % 8) := by rw [hrem]; omega
      simp [hne1, hne2, hlt, p]
    · have hlt' : ¬ (8 * l + z / 8 < rem.length) := hlt
      simp only [hlt', ↓reduceIte]
      by_cases hp135 : p = 135 <;> by_cases hprem : p = rem.length
      · have hc1 : l = 135 / 8 ∧ z / 8 = 135 % 8 := h135.mpr hp135
        have hc2 : l = rem.length / 8 ∧ z / 8 = rem.length % 8 := hrem.mpr hprem
        have hx : (domain ^^^ 0x80).toNat.testBit (z % 8) =
            (domain.toNat.testBit (z % 8) ^^ (0x80 : UInt8).toNat.testBit (z % 8)) := by
          show (domain ^^^ 0x80).toBitVec.getLsbD (z % 8) =
            (domain.toBitVec.getLsbD (z % 8) ^^ (0x80 : UInt8).toBitVec.getLsbD (z % 8))
          rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor]
        have hEq1 : (8 * l + z / 8 == 135) = true := beq_iff_eq.mpr hp135
        have hEq2 : (8 * l + z / 8 == rem.length) = true := beq_iff_eq.mpr hprem
        rw [ite_cond_eq_true _ _ (eq_true hc1), ite_cond_eq_true _ _ (eq_true hc2), hEq1, hEq2]
        simp [hx, Bool.xor_assoc]
      · have hc1 : l = 135 / 8 ∧ z / 8 = 135 % 8 := h135.mpr hp135
        have hc2 : ¬ (l = rem.length / 8 ∧ z / 8 = rem.length % 8) := mt hrem.mp hprem
        have hEq1 : (8 * l + z / 8 == 135) = true := beq_iff_eq.mpr hp135
        have hNe2 : (8 * l + z / 8 == rem.length) = false := beq_eq_false_iff_ne.mpr hprem
        rw [ite_cond_eq_true _ _ (eq_true hc1), ite_cond_eq_false _ _ (eq_false hc2), hEq1, hNe2]
        simp
      · have hc1 : ¬ (l = 135 / 8 ∧ z / 8 = 135 % 8) := mt h135.mp hp135
        have hc2 : l = rem.length / 8 ∧ z / 8 = rem.length % 8 := hrem.mpr hprem
        have hNe1 : (8 * l + z / 8 == 135) = false := beq_eq_false_iff_ne.mpr hp135
        have hEq2 : (8 * l + z / 8 == rem.length) = true := beq_iff_eq.mpr hprem
        rw [ite_cond_eq_false _ _ (eq_false hc1), ite_cond_eq_true _ _ (eq_true hc2), hNe1, hEq2]
        simp
      · have hc1 : ¬ (l = 135 / 8 ∧ z / 8 = 135 % 8) := mt h135.mp hp135
        have hc2 : ¬ (l = rem.length / 8 ∧ z / 8 = rem.length % 8) := mt hrem.mp hprem
        have hNe1 : (8 * l + z / 8 == 135) = false := beq_eq_false_iff_ne.mpr hp135
        have hNe2 : (8 * l + z / 8 == rem.length) = false := beq_eq_false_iff_ne.mpr hprem
        rw [ite_cond_eq_false _ _ (eq_false hc1), ite_cond_eq_false _ _ (eq_false hc2), hNe1, hNe2]
        simp
  · have h1 : ¬ (l = 135 / 8 ∧ z / 8 = 135 % 8) := by omega
    have h2 : ¬ (l = rem.length / 8 ∧ z / 8 = rem.length % 8) := by omega
    have h3 : ¬ (8 * l + z / 8 < rem.length) := by omega
    simp [hl17, h1, h2, h3]

private theorem blockSponge_eq_absorb (domain : UInt8) :
    ∀ (k : Nat) (msg : List UInt8) (st : KeccakState), msg.length / 136 = k →
      let (st1, pos1) := absorbByteList msg st 0
      Dsig.Emit.keccakP12 (xorByteKs (xorByteKs st1 pos1 domain) 135 0x80) =
        (List.range (k + 1)).foldl (fun acc b =>
          let blk : Nat → UInt8 := fun pos =>
            let gPos := 136 * b + pos
            if gPos < msg.length then msg.getD gPos 0
            else (if gPos == msg.length then domain else 0) ^^^ (if pos == 135 then 0x80 else 0)
          Dsig.Emit.keccakP12 (xorBlockKs acc blk)) st
  | 0, msg, st, hk => by
    have hlt : msg.length < 136 := by omega
    simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    rw [absorbByteList_lt_rate msg st 0 (by omega)]
    simp only [Nat.zero_add]
    exact congrArg Dsig.Emit.keccakP12 (xorBlockKs_pad_last st msg hlt domain)
  | k + 1, msg, st, hk => by
    have hge : 136 ≤ msg.length := by omega
    dsimp only
    rw [absorbByteList_full_block msg st hge]
    have hDropLen : (msg.drop 136).length / 136 = k := by simp; omega
    have ih := blockSponge_eq_absorb domain k (msg.drop 136)
      (Dsig.Emit.keccakP12 (xorBlockKs st (fun pos => msg.getD pos 0))) hDropLen
    dsimp only at ih
    rw [ih]
    have hRhs :
        (List.range (k + 1 + 1)).foldl (fun acc b =>
          let blk : Nat → UInt8 := fun pos =>
            let gPos := 136 * b + pos
            if gPos < msg.length then msg.getD gPos 0
            else (if gPos == msg.length then domain else 0) ^^^ (if pos == 135 then 0x80 else 0)
          Dsig.Emit.keccakP12 (xorBlockKs acc blk)) st =
        (List.range (k + 1)).foldl (fun acc b =>
          let blk : Nat → UInt8 := fun pos =>
            let gPos := 136 * (b + 1) + pos
            if gPos < msg.length then msg.getD gPos 0
            else (if gPos == msg.length then domain else 0) ^^^ (if pos == 135 then 0x80 else 0)
          Dsig.Emit.keccakP12 (xorBlockKs acc blk))
          (Dsig.Emit.keccakP12 (xorBlockKs st (fun pos =>
            let gPos := 136 * 0 + pos
            if gPos < msg.length then msg.getD gPos 0
            else (if gPos == msg.length then domain else 0) ^^^ (if pos == 135 then 0x80 else 0)))) := by
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    rw [hRhs]
    have hX0 : xorBlockKs st (fun pos => msg.getD pos 0) =
        xorBlockKs st (fun pos =>
          let gPos := 136 * 0 + pos
          if gPos < msg.length then msg.getD gPos 0
          else (if gPos == msg.length then domain else 0) ^^^ (if pos == 135 then 0x80 else 0)) := by
      apply ks_ext_bit
      intro n hn
      have h1 := ksBit_xorBlockKs st (fun pos => msg.getD pos 0) (n / 64) (n % 64) (by omega) (Nat.mod_lt _ (by decide))
      have h2 := ksBit_xorBlockKs st (fun pos =>
          let gPos := 136 * 0 + pos
          if gPos < msg.length then msg.getD gPos 0
          else (if gPos == msg.length then domain else 0) ^^^ (if pos == 135 then 0x80 else 0))
          (n / 64) (n % 64) (by omega) (Nat.mod_lt _ (by decide))
      rw [show 64 * (n / 64) + n % 64 = n by omega] at h1 h2
      rw [h1, h2]
      by_cases hl : n / 64 < 17
      · have hp : 8 * (n / 64) + (n % 64) / 8 < msg.length := by omega
        simp [hl, hp]
      · simp [hl]
    rw [hX0]
    have hStepEq : ∀ b,
        (fun pos =>
          let gPos := 136 * b + pos
          if gPos < (msg.drop 136).length then (msg.drop 136).getD gPos 0
          else (if gPos == (msg.drop 136).length then domain else 0) ^^^ (if pos == 135 then 0x80 else 0)) =
        (fun pos =>
          let gPos := 136 * (b + 1) + pos
          if gPos < msg.length then msg.getD gPos 0
          else (if gPos == msg.length then domain else 0) ^^^ (if pos == 135 then 0x80 else 0)) := by
      intro b
      funext pos
      simp only [List.length_drop]
      have h1 : (136 * b + pos < msg.length - 136) ↔ (136 * (b + 1) + pos < msg.length) := by omega
      have h2 : (136 * b + pos == msg.length - 136) = (136 * (b + 1) + pos == msg.length) := by
        by_cases he : 136 * b + pos = msg.length - 136
        · have he2 : 136 * (b + 1) + pos = msg.length := by omega
          rw [beq_iff_eq.mpr he, beq_iff_eq.mpr he2]
        · have he2 : 136 * (b + 1) + pos ≠ msg.length := by omega
          rw [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr he2]
      by_cases hlt : 136 * (b + 1) + pos < msg.length
      · simp only [h1.mpr hlt, hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [show 136 + (136 * b + pos) = 136 * (b + 1) + pos by omega]
      · simp only [mt h1.mp hlt, hlt, ↓reduceIte, h2]
    have hFoldCong : ∀ {α β : Type} (l : List α) (acc : β) (f g : β → α → β),
        (∀ acc b, f acc b = g acc b) → l.foldl f acc = l.foldl g acc := by
      intro α β l
      induction l with
      | nil => intro acc f g _; rfl
      | cons x xs ihL => intro acc f g hfg; simp only [List.foldl_cons, hfg]; exact ihL _ f g hfg
    apply hFoldCong
    intro acc b
    dsimp only
    rw [hStepEq b]

private theorem squeezeByteList_32_get (st : KeccakState) :
    ∀ (m pos : Nat), pos + m ≤ 32 →
      (squeezeByteList m pos st).length = m ∧
      ∀ j < m, (squeezeByteList m pos st).getD j 0 =
        ((getLaneKs st ((pos + j) / 8)) >>> ((((pos + j) % 8) * 8).toUInt64)).toUInt8
  | 0, _, _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, pos, hle => by
    unfold squeezeByteList keccakRate
    dsimp only
    have hne : (pos + 1 == 136 && m > 0) = false := by
      have : (pos + 1 == 136) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [this]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ih := squeezeByteList_32_get st m (pos + 1) (by omega)
    refine ⟨by simp [ih.1], ?_⟩
    intro j hj
    cases j with
    | zero => simp [Nat.add_zero]
    | succ j' =>
      simp only [List.getD_cons_succ, show pos + (j' + 1) = pos + 1 + j' by omega]
      exact ih.2 j' (by omega)

theorem turboShake256List_32_bit (msg : List UInt8) (domain : UInt8) (i : Nat) (hi : i < 32) (k : Nat) (hk : k < 8) :
    ((turboShake256List msg domain 32).getD i 0).toNat.testBit k =
      ksBit (blockSpongeFinal msg domain) (64 * (i / 8) + 8 * (i % 8) + k) := by
  unfold turboShake256List
  dsimp only
  have hS := blockSponge_eq_absorb domain (msg.length / 136) msg {} rfl
  dsimp only at hS
  have hAbs : Dsig.Emit.keccakP12
      (xorByteKs (xorByteKs (absorbByteList msg {} 0).1 (absorbByteList msg {} 0).2 domain) (keccakRate - 1) 0x80) =
      blockSpongeFinal msg domain := by
    simpa [blockSpongeFinal, keccakRate] using hS
  rw [hAbs]
  have hSq := (squeezeByteList_32_get (blockSpongeFinal msg domain) 32 0 (by decide)).2 i hi
  simp only [Nat.zero_add] at hSq
  rw [hSq]
  unfold ksBit
  have hDiv : (64 * (i / 8) + 8 * (i % 8) + k) / 64 = i / 8 := by omega
  have hMod : (64 * (i / 8) + 8 * (i % 8) + k) % 64 = 8 * (i % 8) + k := by omega
  rw [hDiv, hMod]
  let lane := getLaneKs (blockSpongeFinal msg domain) (i / 8)
  have hShNat : (((i % 8) * 8).toUInt64).toNat = (i % 8) * 8 := by
    have : (i % 8) * 8 < 2 ^ 64 := by omega
    simp [Nat.mod_eq_of_lt this]
  show (lane >>> ((i % 8) * 8).toUInt64).toUInt8.toNat.testBit k = lane.toBitVec.getLsbD (8 * (i % 8) + k)
  rw [show (lane >>> ((i % 8) * 8).toUInt64).toUInt8.toNat =
      (lane >>> ((i % 8) * 8).toUInt64).toNat % (2 ^ 8) by rfl]
  rw [Nat.testBit_mod_two_pow, show decide (k < 8) = true by simp [hk], Bool.true_and]
  show (lane >>> ((i % 8) * 8).toUInt64).toBitVec.getLsbD k = lane.toBitVec.getLsbD (8 * (i % 8) + k)
  have hUshr : (lane >>> ((i % 8) * 8).toUInt64).toBitVec = lane.toBitVec >>> ((i % 8) * 8) := by
    rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod,
      show (64 : BitVec 64).toNat = 64 by decide]
    have hlt : ((i % 8) * 8).toUInt64.toBitVec.toNat = (i % 8) * 8 := hShNat
    rw [hlt, Nat.mod_eq_of_lt (by omega)]
  rw [hUshr, BitVec.getLsbD_ushiftRight, Nat.mul_comm]

theorem turboShake256List_32_length (msg : List UInt8) (domain : UInt8) :
    (turboShake256List msg domain 32).length = 32 := by
  unfold turboShake256List
  exact (squeezeByteList_32_get _ 32 0 (by decide)).1

end KeccakBitBridge

/-! ### Z-sliced `kblk` and `kf` PIOP tables, gates, and buses -/

private def preCol (rows : Nat) (name : String) (f : Nat → Nat) : EmitColumn :=
  .preprocessedValues name ((List.range rows).map f)

private def zkRc12Bit (r z : Nat) : Nat :=
  b2n ((zkRc12.getD r 0).toNat.testBit z)

private def zkRhoOf (l : Nat) : Nat :=
  (keccakRho.getD l 0).toNat % 64

/-- Affine packing of `n` boolean columns into a single `< 2^n < p61` integer. -/
private def packCols (col : Nat → String) (n : Nat) : EmitExpr :=
  .add ((List.range n).map fun l => .mul [.const (2 ^ l), .col (col l)])

private def pack25KblkIn : EmitExpr :=
  .add ((List.range 25).map fun l =>
    .mul [.const (2 ^ l), .col (if l < 17 then s!"in_{l}" else s!"prev_{l}")])

private def xor2E (x y : EmitExpr) : EmitExpr :=
  .sub (.add [x, y]) (.mul [.const 2, x, y])

private def chiE (e0 e1 e2 : EmitExpr) : EmitExpr :=
  let ne := EmitExpr.sub (.const 1) e1
  .sub (.add [e0, .mul [ne, e2]]) (.mul [.const 2, e0, ne, e2])

/-- Sponge block table (`512` rows = up to `5` `Keccak-p[1600, 12]` blocks × `64` z-slices). -/
def zkKblkTable : EmitTable :=
  { name := "kblk"
    logRows := zkKblkLogRows
    columns :=
      [.preprocessedIndex "i",
       preCol zkKblkRows "live" (fun t => b2n (t < zkKblkLive)),
       preCol zkKblkRows "perm" (fun t => if t < zkKblkLive then t / 64 else 0),
       preCol zkKblkRows "z" (fun t => if t < zkKblkLive then t % 64 else 0),
       .pubCol "is_first_blk",
       .pubCol "is_chain_src",
       .pubCol "is_chain_dst",
       .pubCol "is_last_blk"] ++
      (List.range 17).map (fun l => .pubCol s!"pop_{l}") ++
      (List.range 17).map (fun l => .pubCol s!"pad_{l}") ++
      (List.range 17).map (fun l => .pubCol s!"padv_{l}") ++
      (List.range 4).map (fun k => .pubCol s!"h{k}") ++
      (List.range 25).map (fun l => .committed s!"prev_{l}") ++
      (List.range 17).map (fun l => .committed s!"msg_{l}") ++
      (List.range 17).map (fun l => .committed s!"in_{l}") ++
      (List.range 25).map (fun l => .committed s!"out_{l}") }

/-- Z-sliced `Keccak-p[1600, 12]` table (`4096` rows = `5` perms × `12` rounds × `64` z-slices). -/
def zkKfTable : EmitTable :=
  { name := "kf"
    logRows := zkKfLogRows
    columns :=
      [.preprocessedIndex "i",
       preCol zkKfRows "live" (fun t => b2n (t < zkKfLive)),
       preCol zkKfRows "pz" (fun t => if t < zkKfLive then 64 * (t / 768) + t % 64 else 0),
       preCol zkKfRows "fst" (fun t => b2n (t < zkKfLive && (t / 64) % 12 == 0)),
       preCol zkKfRows "lst" (fun t => b2n (t < zkKfLive && (t / 64) % 12 == 11)),
       preCol zkKfRows "nfst" (fun t => b2n (t < zkKfLive && (t / 64) % 12 != 0)),
       preCol zkKfRows "nlst" (fun t => b2n (t < zkKfLive && (t / 64) % 12 != 11)),
       preCol zkKfRows "rc" (fun t => if t < zkKfLive then zkRc12Bit ((t / 64) % 12) (t % 64) else 0),
       preCol zkKfRows "cz_next" (fun t =>
         if t < zkKfLive then 768 * (t / 768) + 64 * ((t / 64) % 12) + (t % 64 + 1) % 64 else 0)] ++
      ((List.range 24).map fun idx =>
        let l := idx + 1
        preCol zkKfRows s!"rz{l}" (fun t =>
          if t < zkKfLive then 768 * (t / 768) + 64 * ((t / 64) % 12) + (t % 64 + zkRhoOf l) % 64 else 0)) ++
      (List.range 25).map (fun l => .committed s!"a{l}") ++
      (List.range 5).map (fun x => .committed s!"c{x}") ++
      (List.range 5).map (fun x => .committed s!"q{x}") ++
      (List.range 5).map (fun x => .committed s!"r{x}") ++
      (List.range 5).map (fun x => .committed s!"cp{x}") ++
      (List.range 5).map (fun x => .committed s!"d{x}") ++
      (List.range 25).map (fun l => .committed s!"t{l}") ++
      (List.range 25).map (fun l => .committed s!"b{l}") ++
      (List.range 25).map (fun l => .committed s!"o{l}") }

private def zkGatesTokBit (byteTable : String) : List EmitPolyGate :=
  (List.range 8).map fun k => mkBoolGate s!"{byteTable}_bit_{k}_bool" byteTable s!"b{k}"

private def zkGatesTokByte (byteTable byteCol : String) : List EmitPolyGate :=
  [{ name := s!"{byteTable}_byte_bits"
     table := byteTable
     expr := .sub (.col byteCol) (packCols (fun k => s!"b{k}") 8) }]

private def zkGatesKblkChain : List EmitPolyGate :=
  [mkBoolGate "kblk_chain_src_bool" "kblk" "is_chain_src",
   mkBoolGate "kblk_chain_dst_bool" "kblk" "is_chain_dst"]

private def zkGatesKblkPop : List EmitPolyGate :=
  (List.range 17).map fun l => mkBoolGate s!"kblk_pop_{l}_bool" "kblk" s!"pop_{l}"

private def zkGatesKblkPrev : List EmitPolyGate :=
  (List.range 25).map fun l => mkBoolGate s!"kblk_prev_{l}_bool" "kblk" s!"prev_{l}"

private def zkGatesKblkMsg : List EmitPolyGate :=
  (List.range 17).map fun l => mkBoolGate s!"kblk_msg_{l}_bool" "kblk" s!"msg_{l}"

private def zkGatesKblkOut : List EmitPolyGate :=
  (List.range 25).map fun l => mkBoolGate s!"kblk_out_{l}_bool" "kblk" s!"out_{l}"

private def zkGatesKblkFirst : List EmitPolyGate :=
  (List.range 25).map fun l =>
    { name := s!"kblk_first_{l}", table := "kblk",
      expr := .mul [.col "is_first_blk", .col s!"prev_{l}"] }

private def zkGatesKblkPad : List EmitPolyGate :=
  (List.range 17).map fun l =>
    { name := s!"kblk_pad_{l}", table := "kblk",
      expr := .mul [.col s!"pad_{l}", .sub (.col s!"msg_{l}") (.col s!"padv_{l}")] }

private def zkGatesKblkXor : List EmitPolyGate :=
  (List.range 17).map fun l =>
    { name := s!"kblk_xor_{l}", table := "kblk",
      expr := .sub (.col s!"in_{l}") (xor2E (.col s!"prev_{l}") (.col s!"msg_{l}")) }

private def zkGatesCommit : List EmitPolyGate :=
  (List.range 4).map fun k =>
    { name := s!"commit_{k}", table := "kblk",
      expr := .mul [.col "is_last_blk", .sub (.col s!"out_{k}") (.col s!"h{k}")] }

private def zkGatesKfA : List EmitPolyGate :=
  (List.range 25).map fun l => mkBoolGate s!"kf_a_{l}_bool" "kf" s!"a{l}"

private def zkGatesKfC : List EmitPolyGate :=
  (List.range 5).map fun x => mkBoolGate s!"kf_c_{x}_bool" "kf" s!"c{x}"

private def zkGatesKfQ : List EmitPolyGate :=
  (List.range 5).map fun x => mkBoolGate s!"kf_q_{x}_bool" "kf" s!"q{x}"

private def zkGatesKfR : List EmitPolyGate :=
  (List.range 5).map fun x => mkBoolGate s!"kf_r_{x}_bool" "kf" s!"r{x}"

private def zkGatesKfCp : List EmitPolyGate :=
  (List.range 5).map fun x => mkBoolGate s!"kf_cp_{x}_bool" "kf" s!"cp{x}"

private def zkGatesKfPar : List EmitPolyGate :=
  (List.range 5).map fun x =>
    { name := s!"kf_par_{x}", table := "kf",
      expr := .sub
        (.add [.col s!"a{x}", .col s!"a{x + 5}", .col s!"a{x + 10}", .col s!"a{x + 15}", .col s!"a{x + 20}"])
        (.add [.col s!"c{x}", .mul [.const 2, .col s!"q{x}"], .mul [.const 2, .col s!"r{x}"]]) }

private def zkGatesKfD : List EmitPolyGate :=
  (List.range 5).map fun x =>
    { name := s!"kf_d_{x}", table := "kf",
      expr := .sub (.col s!"d{x}") (xor2E (.col s!"c{(x + 4) % 5}") (.col s!"cp{(x + 1) % 5}")) }

private def zkGatesKfT : List EmitPolyGate :=
  (List.range 25).map fun l =>
    { name := s!"kf_t_{l}", table := "kf",
      expr := .sub (.col s!"t{l}") (xor2E (.col s!"a{l}") (.col s!"d{l % 5}")) }

private def zkGatesKfB0O0 : List EmitPolyGate :=
  [{ name := "kf_b0", table := "kf", expr := .sub (.col "b0") (.col "t0") },
   { name := "kf_out_0", table := "kf",
     expr := .sub (.col "o0") (xor2E (chiE (.col "b0") (.col "b1") (.col "b2")) (.col "rc")) }]

private def zkGatesKfOut : List EmitPolyGate :=
  (List.range 24).map fun idx =>
    let i := idx + 1
    let y := 5 * (i / 5)
    let i1 := (i + 1) % 5 + y
    let i2 := (i + 2) % 5 + y
    { name := s!"kf_out_{i}", table := "kf",
      expr := .sub (.col s!"o{i}") (chiE (.col s!"b{i}") (.col s!"b{i1}") (.col s!"b{i2}")) }

def zkCommitGates (byteTable byteCol : String) : List EmitPolyGate :=
  [zkGatesTokBit byteTable, zkGatesTokByte byteTable byteCol, zkGatesKblkChain,
   zkGatesKblkPop, zkGatesKblkPrev, zkGatesKblkMsg, zkGatesKblkOut,
   zkGatesKblkFirst, zkGatesKblkPad, zkGatesKblkXor, zkGatesCommit,
   zkGatesKfA, zkGatesKfC, zkGatesKfQ, zkGatesKfR, zkGatesKfCp,
   zkGatesKfPar, zkGatesKfD, zkGatesKfT, zkGatesKfB0O0, zkGatesKfOut].flatten

private theorem mem_zkCommitGates_of_part {bt bc : String} {part : List EmitPolyGate} {g : EmitPolyGate}
    (hPart : part ∈ [zkGatesTokBit bt, zkGatesTokByte bt bc, zkGatesKblkChain,
      zkGatesKblkPop, zkGatesKblkPrev, zkGatesKblkMsg, zkGatesKblkOut,
      zkGatesKblkFirst, zkGatesKblkPad, zkGatesKblkXor, zkGatesCommit,
      zkGatesKfA, zkGatesKfC, zkGatesKfQ, zkGatesKfR, zkGatesKfCp,
      zkGatesKfPar, zkGatesKfD, zkGatesKfT, zkGatesKfB0O0, zkGatesKfOut])
    (hMem : g ∈ part) : g ∈ zkCommitGates bt bc :=
  List.mem_flatten.mpr ⟨part, hPart, hMem⟩

private theorem mem_zkCommitGates_tokBit (bt bc : String) {k : Nat} (hk : k < 8) :
    mkBoolGate s!"{bt}_bit_{k}_bool" bt s!"b{k}" ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesTokBit bt) (by simp) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

private theorem mem_zkCommitGates_tokByte (bt bc : String) :
    EmitPolyGate.mk s!"{bt}_byte_bits" bt (.sub (.col bc) (packCols (fun k => s!"b{k}") 8)) ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesTokByte bt bc) (by simp) (List.mem_singleton.mpr rfl)

private theorem mem_zkCommitGates_kblkPrev (bt bc : String) {l : Nat} (hl : l < 25) :
    mkBoolGate s!"kblk_prev_{l}_bool" "kblk" s!"prev_{l}" ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKblkPrev) (by simp) (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)

private theorem mem_zkCommitGates_kblkMsg (bt bc : String) {l : Nat} (hl : l < 17) :
    mkBoolGate s!"kblk_msg_{l}_bool" "kblk" s!"msg_{l}" ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKblkMsg) (by simp) (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)

private theorem mem_zkCommitGates_kblkOut (bt bc : String) {l : Nat} (hl : l < 25) :
    mkBoolGate s!"kblk_out_{l}_bool" "kblk" s!"out_{l}" ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKblkOut) (by simp) (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)

private theorem mem_zkCommitGates_kblkFirst (bt bc : String) {l : Nat} (hl : l < 25) :
    EmitPolyGate.mk s!"kblk_first_{l}" "kblk" (.mul [.col "is_first_blk", .col s!"prev_{l}"]) ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKblkFirst) (by simp) (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)

private theorem mem_zkCommitGates_kblkPad (bt bc : String) {l : Nat} (hl : l < 17) :
    EmitPolyGate.mk s!"kblk_pad_{l}" "kblk" (.mul [.col s!"pad_{l}", .sub (.col s!"msg_{l}") (.col s!"padv_{l}")]) ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKblkPad) (by simp) (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)

private theorem mem_zkCommitGates_kblkXor (bt bc : String) {l : Nat} (hl : l < 17) :
    EmitPolyGate.mk s!"kblk_xor_{l}" "kblk" (.sub (.col s!"in_{l}") (xor2E (.col s!"prev_{l}") (.col s!"msg_{l}"))) ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKblkXor) (by simp) (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)

private theorem mem_zkCommitGates_commit (bt bc : String) {k : Nat} (hk : k < 4) :
    EmitPolyGate.mk s!"commit_{k}" "kblk" (.mul [.col "is_last_blk", .sub (.col s!"out_{k}") (.col s!"h{k}")]) ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesCommit) (by simp) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

private theorem mem_zkCommitGates_kfA (bt bc : String) {l : Nat} (hl : l < 25) :
    mkBoolGate s!"kf_a_{l}_bool" "kf" s!"a{l}" ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKfA) (by simp) (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)

private theorem mem_zkCommitGates_kfC (bt bc : String) {x : Nat} (hx : x < 5) :
    mkBoolGate s!"kf_c_{x}_bool" "kf" s!"c{x}" ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKfC) (by simp) (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩)

private theorem mem_zkCommitGates_kfQ (bt bc : String) {x : Nat} (hx : x < 5) :
    mkBoolGate s!"kf_q_{x}_bool" "kf" s!"q{x}" ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKfQ) (by simp) (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩)

private theorem mem_zkCommitGates_kfR (bt bc : String) {x : Nat} (hx : x < 5) :
    mkBoolGate s!"kf_r_{x}_bool" "kf" s!"r{x}" ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKfR) (by simp) (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩)

private theorem mem_zkCommitGates_kfCp (bt bc : String) {x : Nat} (hx : x < 5) :
    mkBoolGate s!"kf_cp_{x}_bool" "kf" s!"cp{x}" ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKfCp) (by simp) (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩)

private theorem mem_zkCommitGates_kfPar (bt bc : String) {x : Nat} (hx : x < 5) :
    EmitPolyGate.mk s!"kf_par_{x}" "kf"
      (.sub (.add [.col s!"a{x}", .col s!"a{x + 5}", .col s!"a{x + 10}", .col s!"a{x + 15}", .col s!"a{x + 20}"])
            (.add [.col s!"c{x}", .mul [.const 2, .col s!"q{x}"], .mul [.const 2, .col s!"r{x}"]])) ∈
      zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKfPar) (by simp) (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩)

private theorem mem_zkCommitGates_kfD (bt bc : String) {x : Nat} (hx : x < 5) :
    EmitPolyGate.mk s!"kf_d_{x}" "kf"
      (.sub (.col s!"d{x}") (xor2E (.col s!"c{(x + 4) % 5}") (.col s!"cp{(x + 1) % 5}"))) ∈
      zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKfD) (by simp) (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩)

private theorem mem_zkCommitGates_kfT (bt bc : String) {l : Nat} (hl : l < 25) :
    EmitPolyGate.mk s!"kf_t_{l}" "kf" (.sub (.col s!"t{l}") (xor2E (.col s!"a{l}") (.col s!"d{l % 5}"))) ∈
      zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKfT) (by simp) (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)

private theorem mem_zkCommitGates_kfB0 (bt bc : String) :
    EmitPolyGate.mk "kf_b0" "kf" (.sub (.col "b0") (.col "t0")) ∈ zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKfB0O0) (by simp) (by simp [zkGatesKfB0O0])

private theorem mem_zkCommitGates_kfOut0 (bt bc : String) :
    EmitPolyGate.mk "kf_out_0" "kf" (.sub (.col "o0") (xor2E (chiE (.col "b0") (.col "b1") (.col "b2")) (.col "rc"))) ∈
      zkCommitGates bt bc :=
  mem_zkCommitGates_of_part (part := zkGatesKfB0O0) (by simp) (by simp [zkGatesKfB0O0])

private theorem mem_zkCommitGates_kfOut (bt bc : String) {l : Nat} (hl1 : 1 ≤ l) (hl2 : l < 25) :
    let y := 5 * (l / 5)
    let i1 := (l + 1) % 5 + y
    let i2 := (l + 2) % 5 + y
    EmitPolyGate.mk s!"kf_out_{l}" "kf" (.sub (.col s!"o{l}") (chiE (.col s!"b{l}") (.col s!"b{i1}") (.col s!"b{i2}"))) ∈
      zkCommitGates bt bc := by
  refine mem_zkCommitGates_of_part (part := zkGatesKfOut) (by simp) (List.mem_map.mpr ⟨l - 1, List.mem_range.mpr (by omega), ?_⟩)
  simp [show l - 1 + 1 = l by omega]

def zkSegBitsBus (byteTable liveCol : String) : EmitLinMemBus :=
  { name := "seg_bits"
    terms :=
      ((List.range 8).map fun k =>
        { op := "push", table := byteTable, multiplicity := .col liveCol,
          tuple := [.add [.col "seg_z0", .const k], .col "seg_lane", .col s!"b{k}"] }) ++
      ((List.range 17).map fun l =>
        { op := "pop", table := "kblk", multiplicity := .col s!"pop_{l}",
          tuple := [.col "i", .const l, .col s!"msg_{l}"] }) }

def zkKblkChainBus : EmitLinMemBus :=
  { name := "kblk_chain"
    terms := [
      { op := "push", table := "kblk", multiplicity := .col "is_chain_src",
        tuple := [.add [.col "i", .const 64], packCols (fun l => s!"out_{l}") 25] },
      { op := "pop", table := "kblk", multiplicity := .col "is_chain_dst",
        tuple := [.col "i", packCols (fun l => s!"prev_{l}") 25] }
    ] }

def zkKblkInBus : EmitLinMemBus :=
  { name := "kblk_in"
    terms := [
      { op := "push", table := "kblk", multiplicity := .col "live",
        tuple := [.col "i", pack25KblkIn] },
      { op := "pop", table := "kf", multiplicity := .col "fst",
        tuple := [.col "pz", packCols (fun l => s!"a{l}") 25] }
    ] }

def zkKblkOutBus : EmitLinMemBus :=
  { name := "kblk_out"
    terms := [
      { op := "push", table := "kf", multiplicity := .col "lst",
        tuple := [.col "pz", packCols (fun l => s!"o{l}") 25] },
      { op := "pop", table := "kblk", multiplicity := .col "live",
        tuple := [.col "i", packCols (fun l => s!"out_{l}") 25] }
    ] }

def zkKfChainBus : EmitLinMemBus :=
  { name := "kf_chain"
    terms := [
      { op := "push", table := "kf", multiplicity := .col "nlst",
        tuple := [.add [.col "i", .const 64], packCols (fun l => s!"o{l}") 25] },
      { op := "pop", table := "kf", multiplicity := .col "nfst",
        tuple := [.col "i", packCols (fun l => s!"a{l}") 25] }
    ] }

def zkKfCprevBus : EmitLinMemBus :=
  { name := "kf_cprev"
    terms := [
      { op := "push", table := "kf", multiplicity := .col "live",
        tuple := [.col "cz_next", packCols (fun x => s!"c{x}") 5] },
      { op := "pop", table := "kf", multiplicity := .col "live",
        tuple := [.col "i", packCols (fun x => s!"cp{x}") 5] }
    ] }

def zkKfRhoBus : EmitLinMemBus :=
  { name := "kf_rho"
    terms :=
      ((List.range 24).map fun idx =>
        let l := idx + 1
        { op := "push", table := "kf", multiplicity := .col "live",
          tuple := [.col s!"rz{l}", .const l, .col s!"t{l}"] }) ++
      ((List.range 24).map fun idx =>
        let i := idx + 1
        { op := "pop", table := "kf", multiplicity := .col "live",
          tuple := [.col "i", .const (piSrc i), .col s!"b{i}"] }) }

def zkCommitBuses (byteTable liveCol : String) : List EmitLinMemBus :=
  [zkSegBitsBus byteTable liveCol, zkKblkChainBus, zkKblkInBus, zkKblkOutBus,
   zkKfChainBus, zkKfCprevBus, zkKfRhoBus]

/-! ### Generic in-circuit `TurboSHAKE256` segment commitment soundness theorem -/

/-- A committed private segment span inside a byte table: row range `[start, start + len)` mapped
    to `kblk` permutation blocks `[blk0, blk0 + zkSegNumBlocks len)`. -/
structure SegSpanSpec where
  start : Nat
  len : Nat
  blk0 : Nat

/-- Extract the 32-byte blinding salt committed in `kblk` block `blk0` (`msg_0..3`). -/
def extractKblkSalt (wit : TableAssignment) (blk0 : Nat) : List Nat :=
  (List.range zkSegSaltBytes).map fun byteIdx =>
    let l := byteIdx / 8
    let boff := byteIdx % 8
    (List.range 8).foldl (fun acc k =>
      acc + (2 ^ k) * (wit "kblk" s!"msg_{l}" (64 * blk0 + 8 * boff + k)).val) 0

/-- Public layout invariants established by the verifier when populating the `TurboSHAKE256`
    commitment public columns for a segment span `sp`. -/
structure ValidSegLayout (byteTable liveCol : String) (N : Nat)
    (pub : TableAssignment) (sp : SegSpanSpec) (commit : List Nat) : Prop where
  len_pos : 0 < sp.len
  in_rows : sp.start + sp.len ≤ N
  in_perm : sp.blk0 + zkSegNumBlocks sp.len ≤ zkSegMaxPerms
  commit_len : commit.length = zkSegCommitBytes
  commit_lt : ∀ x ∈ commit, x < 256
  live_on : ∀ r, sp.start ≤ r → r < sp.start + sp.len → pub byteTable liveCol r = Fp61.ofNat 1
  route_unique : ∀ r, r < N → pub byteTable liveCol r = Fp61.ofNat 1 →
    ∀ k < 8, ∀ o < sp.len, ∀ k' < 8,
      let gPos := zkSegSaltBytes + o
      let b := gPos / zkSegRate
      let pos := gPos % zkSegRate
      CommRingOps.add (pub byteTable "seg_z0" r) (Fp61.ofNat k) =
        Fp61.ofNat (64 * (sp.blk0 + b) + 8 * (pos % 8) + k') →
      pub byteTable "seg_lane" r = Fp61.ofNat (pos / 8) →
      r = sp.start + o ∧ k = k'
  first_blk_on : ∀ z < 64, pub "kblk" "is_first_blk" (64 * sp.blk0 + z) = Fp61.ofNat 1
  chain_src_on : ∀ b, b + 1 < zkSegNumBlocks sp.len → ∀ z < 64,
    pub "kblk" "is_chain_src" (64 * (sp.blk0 + b) + z) = Fp61.ofNat 1
  chain_dst_on : ∀ b, 1 ≤ b → b < zkSegNumBlocks sp.len → ∀ z < 64,
    pub "kblk" "is_chain_dst" (64 * (sp.blk0 + b) + z) = Fp61.ofNat 1
  pop_on : ∀ b < zkSegNumBlocks sp.len, ∀ l < 17, ∀ z < 64,
    let gPos := zkSegRate * b + 8 * l + z / 8
    pub "kblk" s!"pop_{l}" (64 * (sp.blk0 + b) + z) =
      Fp61.ofNat (if zkSegSaltBytes ≤ gPos ∧ gPos < zkSegSaltBytes + sp.len then 1 else 0)
  pad_on : ∀ b < zkSegNumBlocks sp.len, ∀ l < 17, ∀ z < 64,
    let gPos := zkSegRate * b + 8 * l + z / 8
    pub "kblk" s!"pad_{l}" (64 * (sp.blk0 + b) + z) =
      Fp61.ofNat (if zkSegSaltBytes + sp.len ≤ gPos then 1 else 0)
  padv_on : ∀ b < zkSegNumBlocks sp.len, ∀ l < 17, ∀ z < 64,
    let pos := 8 * l + z / 8
    let gPos := zkSegRate * b + pos
    zkSegSaltBytes + sp.len ≤ gPos →
    pub "kblk" s!"padv_{l}" (64 * (sp.blk0 + b) + z) =
      Fp61.ofNat (b2n ((zkPadByte (zkSegSaltBytes + sp.len) b pos).toNat.testBit (z % 8)))
  last_blk_on : ∀ z < 64,
    pub "kblk" "is_last_blk" (64 * (sp.blk0 + zkSegNumBlocks sp.len - 1) + z) = Fp61.ofNat 1
  h_on : ∀ k < 4, ∀ z < 64,
    pub "kblk" s!"h{k}" (64 * (sp.blk0 + zkSegNumBlocks sp.len - 1) + z) =
      Fp61.ofNat (b2n ((commit.getD (8 * k + z / 8) 0).testBit (z % 8)))

private theorem linmem_pop_mem_push {d : CanonicalDescriptor} {pub w : TableAssignment}
    {bus : EmitLinMemBus} {pushes pops : List (List Fp61)}
    (hSat : linmemBusSat d pub w bus = true)
    (hPush : collectLinMemOp d pub w "push" bus.terms = some pushes)
    (hPop : collectLinMemOp d pub w "pop" bus.terms = some pops)
    {tup : List Fp61} (hMem : tup ∈ pops) : tup ∈ pushes := by
  unfold linmemBusSat at hSat
  rw [hPush, hPop] at hSat
  simp only [Bool.and_eq_true] at hSat
  have hCount : pushes.count tup = pops.count tup := by
    have hAll := List.all_eq_true.mp hSat.2 tup (List.mem_append_right _ hMem)
    exact of_decide_eq_true hAll
  have hPos : 0 < pops.count tup := List.count_pos_iff.mpr hMem
  exact List.count_pos_iff.mp (hCount ▸ hPos)

private theorem linmem_collect_mem {d : CanonicalDescriptor} {pub w : TableAssignment}
    {term : EmitLinMemTerm} {tbl : EmitTable}
    (hTbl : d.tables.find? (fun t => t.name == term.table) = some tbl)
    {tups : List (List Fp61)} (hCol : linmemTermCollect d pub w term = some tups) :
    ∀ t, t ∈ tups ↔
      ∃ r < 1 <<< tbl.logRows,
        evalEmitExpr (evalEmitColAt (d := d) pub w tbl r) term.multiplicity = Fp61.ofNat 1 ∧
        evalEmitTuple (evalEmitColAt (d := d) pub w tbl r) term.tuple = t := by
  unfold linmemTermCollect at hCol
  rw [hTbl] at hCol
  dsimp only at hCol
  split at hCol
  · have hEq := Option.some.inj hCol
    subst hEq
    intro t
    simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨r, ⟨hr, hm⟩, rfl⟩; exact ⟨r, hr, hm, rfl⟩
    · rintro ⟨r, hr, hm, rfl⟩; exact ⟨r, ⟨hr, hm⟩, rfl⟩
  · cases hCol

private theorem collectLinMemOp_mem {d : CanonicalDescriptor} {pub w : TableAssignment}
    {wantOp : String} : ∀ {terms : List EmitLinMemTerm} {out : List (List Fp61)},
    collectLinMemOp d pub w wantOp terms = some out →
    ∀ t, t ∈ out ↔
      ∃ term ∈ terms, term.op = wantOp ∧ ∃ tups, linmemTermCollect d pub w term = some tups ∧ t ∈ tups
  | [], out, h => by simp only [collectLinMemOp, Option.some.injEq] at h; subst h; simp
  | term :: rest, out, h => by
    unfold collectLinMemOp at h
    cases h1 : linmemTermCollect d pub w term with
    | none => simp [h1] at h
    | some tups =>
      cases h2 : collectLinMemOp d pub w wantOp rest with
      | none => simp [h1, h2] at h
      | some restOut =>
        simp only [h1, h2] at h
        have ih := collectLinMemOp_mem h2
        intro t
        by_cases hop : term.op = wantOp
        · simp only [hop, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h; rw [List.mem_append, ih]
          constructor
          · rintro (ht | ⟨tm, htm, hto, ts, htc, htt⟩)
            · exact ⟨term, List.mem_cons_self, hop, tups, h1, ht⟩
            · exact ⟨tm, List.mem_cons_of_mem _ htm, hto, ts, htc, htt⟩
          · rintro ⟨tm, htm, hto, ts, htc, htt⟩
            rcases List.mem_cons.mp htm with rfl | htm
            · rw [h1] at htc; exact Or.inl (Option.some.inj htc ▸ htt)
            · exact Or.inr ⟨tm, htm, hto, ts, htc, htt⟩
        · simp only [beq_eq_false_iff_ne.mpr hop, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h; rw [ih]
          constructor
          · rintro ⟨tm, htm, hto, ts, htc, htt⟩
            exact ⟨tm, List.mem_cons_of_mem _ htm, hto, ts, htc, htt⟩
          · rintro ⟨tm, htm, hto, ts, htc, htt⟩
            rcases List.mem_cons.mp htm with rfl | htm
            · exact absurd hto hop
            · exact ⟨tm, htm, hto, ts, htc, htt⟩

private theorem linmem_some_of_sat {d : CanonicalDescriptor} {pub w : TableAssignment}
    {bus : EmitLinMemBus} (hSat : linmemBusSat d pub w bus = true) :
    ∃ pushes pops,
      collectLinMemOp d pub w "push" bus.terms = some pushes ∧
      collectLinMemOp d pub w "pop" bus.terms = some pops := by
  unfold linmemBusSat at hSat
  cases h1 : collectLinMemOp d pub w "push" bus.terms with
  | none => simp [h1] at hSat
  | some pushes =>
    cases h2 : collectLinMemOp d pub w "pop" bus.terms with
    | none => simp [h1, h2] at hSat
    | some pops => exact ⟨pushes, pops, rfl, rfl⟩

private theorem collectLinMemOp_term_some {d : CanonicalDescriptor} {pub w : TableAssignment}
    {wantOp : String} : ∀ {terms : List EmitLinMemTerm} {out : List (List Fp61)},
    collectLinMemOp d pub w wantOp terms = some out →
    ∀ term ∈ terms, ∃ tups, linmemTermCollect d pub w term = some tups
  | [], _, _, _, h => absurd h List.not_mem_nil
  | term :: rest, out, h, tm, htm => by
    unfold collectLinMemOp at h
    cases h1 : linmemTermCollect d pub w term with
    | none => simp [h1] at h
    | some tups =>
      cases h2 : collectLinMemOp d pub w wantOp rest with
      | none => simp [h1, h2] at h
      | some restOut =>
        rcases List.mem_cons.mp htm with rfl | htm
        · exact ⟨tups, h1⟩
        · exact collectLinMemOp_term_some h2 tm htm

private theorem fp_bool_of_gate {x : Fp61}
    (h : CommRingOps.mul x (CommRingOps.sub (Fp61.ofNat 1) x) = Fp61.ofNat 0) :
    x = Fp61.ofNat 0 ∨ x = Fp61.ofNat 1 := by
  have h0 : x = (CommRingOps.zero : Fp61) ∨ CommRingOps.sub (Fp61.ofNat 1) x = (CommRingOps.zero : Fp61) :=
    LawfulIntegralDomain.mul_eq_zero x (CommRingOps.sub (Fp61.ofNat 1) x) h
  rcases h0 with hx | hx
  · exact Or.inl hx
  · exact Or.inr (LawfulCommRing.eq_of_sub_eq_zero hx).symm

private theorem fp61_zero_ne_one : Fp61.ofNat 0 ≠ Fp61.ofNat 1 := by decide
private theorem fp61_one_mul (x : Fp61) : CommRingOps.mul (Fp61.ofNat 1) x = x := LawfulCommRing.one_mul x

private theorem eval_mkBoolGate {env : String → Fp61} {name tbl col : String}
    (h : evalEmitExpr env (mkBoolGate name tbl col).expr = Fp61.ofNat 0) :
    env col = Fp61.ofNat 0 ∨ env col = Fp61.ofNat 1 := by
  simp only [mkBoolGate, evalEmitExpr, evalEmitMul, LawfulCommRing.mul_one] at h
  exact fp_bool_of_gate h

private def fpOfBool (b : Bool) : Fp61 := Fp61.ofNat (b2n b)

private theorem fpOfBool_inj {a b : Bool} (h : fpOfBool a = fpOfBool b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem isBit_iff_exists_bool {x : Fp61} :
    (x = Fp61.ofNat 0 ∨ x = Fp61.ofNat 1) ↔ ∃ b : Bool, x = fpOfBool b := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, rfl⟩
    cases b <;> simp [fpOfBool, b2n]

private theorem eval_xor2E {env : String → Fp61} {e₁ e₂ : EmitExpr} {a b : Bool}
    (h1 : evalEmitExpr env e₁ = fpOfBool a) (h2 : evalEmitExpr env e₂ = fpOfBool b) :
    evalEmitExpr env (xor2E e₁ e₂) = fpOfBool (a ^^ b) := by
  simp only [xor2E, evalEmitExpr, evalEmitAdd, evalEmitMul, h1, h2, LawfulCommRing.add_zero, LawfulCommRing.mul_one]
  cases a <;> cases b <;> decide

private theorem eval_chiE {env : String → Fp61} {e₀ e₁ e₂ : EmitExpr} {a b c : Bool}
    (h0 : evalEmitExpr env e₀ = fpOfBool a)
    (h1 : evalEmitExpr env e₁ = fpOfBool b)
    (h2 : evalEmitExpr env e₂ = fpOfBool c) :
    evalEmitExpr env (chiE e₀ e₁ e₂) = fpOfBool (a ^^ (!b && c)) := by
  simp only [chiE, evalEmitExpr, evalEmitAdd, evalEmitMul, h0, h1, h2, LawfulCommRing.add_zero, LawfulCommRing.mul_one]
  cases a <;> cases b <;> cases c <;> decide

private def bitsNatSum (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsNatSum f n + (2 ^ n) * b2n (f n)

private theorem bitsNatSum_lt (f : Nat → Bool) : ∀ n, bitsNatSum f n < 2 ^ n
  | 0 => by simp [bitsNatSum]
  | n + 1 => by
    have ih := bitsNatSum_lt f n
    have hMul : 2 ^ n * b2n (f n) ≤ 2 ^ n := by cases f n <;> simp [b2n]
    simp only [bitsNatSum, Nat.pow_succ]
    omega

private theorem bitsNatSum_testBit (f : Nat → Bool) :
    ∀ n k, k < n → (bitsNatSum f n).testBit k = f k
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, hk => by
    unfold bitsNatSum
    have ih := bitsNatSum_testBit f n
    have hlt := bitsNatSum_lt f n
    by_cases hkn : k = n
    · subst hkn
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (bitsNatSum f k + 2 ^ k * b2n (f k)) / 2 ^ k = b2n (f k) := by
        rw [Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
          Nat.div_eq_of_lt hlt, Nat.add_zero]
      rw [hdiv]
      cases f k <;> decide
    · have hklt : k < n := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (bitsNatSum f n + 2 ^ n * b2n (f n)) / 2 ^ k =
          bitsNatSum f n / 2 ^ k + 2 ^ (n - k) * b2n (f n) := by
        have hpow : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow, Nat.mul_assoc, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc,
          Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
      rw [hdiv]
      have heven : 2 ^ (n - k) * b2n (f n) % 2 = 0 := by
        cases hnk : n - k with
        | zero => omega
        | succ d =>
          rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 _, ← Nat.mul_assoc]
          exact Nat.mul_mod_left _ 2
      have hmod : (bitsNatSum f n / 2 ^ k + 2 ^ (n - k) * b2n (f n)) % 2 = bitsNatSum f n / 2 ^ k % 2 := by
        omega
      rw [hmod, ← Nat.testBit_eq_decide_div_mod_eq]
      exact ih k hklt

private theorem bitsNatSum_inj {f g : Nat → Bool} {n : Nat} (hn : n ≤ 30)
    (heq : Fp61.ofNat (bitsNatSum f n) = Fp61.ofNat (bitsNatSum g n)) :
    ∀ k < n, f k = g k := by
  have h2n : 2 ^ n < p61 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hn) (by decide : 2 ^ 30 < p61)
  have hNat : bitsNatSum f n = bitsNatSum g n :=
    fp61_ofNat_inj_lt (Nat.lt_trans (bitsNatSum_lt f n) h2n) (Nat.lt_trans (bitsNatSum_lt g n) h2n) heq
  intro k hk
  rw [← bitsNatSum_testBit f n k hk, ← bitsNatSum_testBit g n k hk, hNat]

private theorem eval_packCols_aux (env : String → Fp61) (col : Nat → String) (f : Nat → Bool) :
    ∀ n, (∀ l < n, env (col l) = fpOfBool (f l)) →
      evalEmitAdd env ((List.range n).map fun l => .mul [.const (2 ^ l), .col (col l)]) =
        Fp61.ofNat (bitsNatSum f n)
  | 0, _ => rfl
  | n + 1, hf => by
    have hAppend : ∀ xs ys : List EmitExpr,
        evalEmitAdd env (xs ++ ys) = CommRingOps.add (evalEmitAdd env xs) (evalEmitAdd env ys) := by
      intro xs ys
      induction xs with
      | nil => exact (LawfulCommRing.zero_add _).symm
      | cons a as ih =>
        show CommRingOps.add (evalEmitExpr env a) (evalEmitAdd env (as ++ ys)) = _
        rw [ih, ← LawfulCommRing.add_assoc]; rfl
    rw [List.range_succ, List.map_append, hAppend, eval_packCols_aux env col f n (fun l hl => hf l (by omega))]
    simp only [List.map_singleton, evalEmitAdd, evalEmitExpr, evalEmitMul, hf n (Nat.lt_succ_self n),
      LawfulCommRing.add_zero, LawfulCommRing.mul_one, bitsNatSum, fpOfBool]
    rw [Fp61.ofNat_add_ring]
    congr 1
    apply Fp61.ext
    show ((2 ^ n) % p61 * (b2n (f n) % p61)) % p61 = (2 ^ n * b2n (f n)) % p61
    rw [← Nat.mul_mod]

private theorem eval_packCols (env : String → Fp61) (col : Nat → String) (n : Nat) (f : Nat → Bool)
    (hf : ∀ l < n, env (col l) = fpOfBool (f l)) :
    evalEmitExpr env (packCols col n) = Fp61.ofNat (bitsNatSum f n) :=
  eval_packCols_aux env col f n hf

private theorem eval_pack25KblkIn (env : String → Fp61) (f : Nat → Bool)
    (hf : ∀ l < 25, env (if l < 17 then s!"in_{l}" else s!"prev_{l}") = fpOfBool (f l)) :
    evalEmitExpr env pack25KblkIn = Fp61.ofNat (bitsNatSum f 25) :=
  eval_packCols_aux env (fun l => if l < 17 then s!"in_{l}" else s!"prev_{l}") f 25 hf

private theorem eval_kblk_col {d : CanonicalDescriptor} (pub w : TableAssignment) (r : Nat) :
    (evalEmitColAt (d := d) pub w zkKblkTable r "i" = Fp61.ofNat r) ∧
    (r < zkKblkRows → evalEmitColAt (d := d) pub w zkKblkTable r "live" = Fp61.ofNat (b2n (r < zkKblkLive))) ∧
    (evalEmitColAt (d := d) pub w zkKblkTable r "is_first_blk" = pub "kblk" "is_first_blk" r) ∧
    (evalEmitColAt (d := d) pub w zkKblkTable r "is_chain_src" = pub "kblk" "is_chain_src" r) ∧
    (evalEmitColAt (d := d) pub w zkKblkTable r "is_chain_dst" = pub "kblk" "is_chain_dst" r) ∧
    (evalEmitColAt (d := d) pub w zkKblkTable r "is_last_blk" = pub "kblk" "is_last_blk" r) ∧
    (∀ l < 17, evalEmitColAt (d := d) pub w zkKblkTable r s!"pop_{l}" = pub "kblk" s!"pop_{l}" r) ∧
    (∀ l < 17, evalEmitColAt (d := d) pub w zkKblkTable r s!"pad_{l}" = pub "kblk" s!"pad_{l}" r) ∧
    (∀ l < 17, evalEmitColAt (d := d) pub w zkKblkTable r s!"padv_{l}" = pub "kblk" s!"padv_{l}" r) ∧
    (∀ k < 4, evalEmitColAt (d := d) pub w zkKblkTable r s!"h{k}" = pub "kblk" s!"h{k}" r) ∧
    (∀ l < 25, evalEmitColAt (d := d) pub w zkKblkTable r s!"prev_{l}" = w "kblk" s!"prev_{l}" r) ∧
    (∀ l < 17, evalEmitColAt (d := d) pub w zkKblkTable r s!"msg_{l}" = w "kblk" s!"msg_{l}" r) ∧
    (∀ l < 17, evalEmitColAt (d := d) pub w zkKblkTable r s!"in_{l}" = w "kblk" s!"in_{l}" r) ∧
    (∀ l < 25, evalEmitColAt (d := d) pub w zkKblkTable r s!"out_{l}" = w "kblk" s!"out_{l}" r) := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hr
    show Fp61.ofNat ((((List.range zkKblkRows).map fun t => b2n (t < zkKblkLive))[r]?).getD 0) = _
    rw [List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
  · intro l hl; match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ => rfl
    | _ + 17, h => omega
  · intro l hl; match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ => rfl
    | _ + 17, h => omega
  · intro l hl; match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ => rfl
    | _ + 17, h => omega
  · intro k hk; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, h => omega
  · intro l hl; match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _
    | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
    | _ + 25, h => omega
  · intro l hl; match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ => rfl
    | _ + 17, h => omega
  · intro l hl; match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ => rfl
    | _ + 17, h => omega
  · intro l hl; match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _
    | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
    | _ + 25, h => omega

private theorem eval_kf_pre {d : CanonicalDescriptor} (pub w : TableAssignment) (t : Nat) (ht : t < zkKfRows) :
    (evalEmitColAt (d := d) pub w zkKfTable t "i" = Fp61.ofNat t) ∧
    (evalEmitColAt (d := d) pub w zkKfTable t "live" = Fp61.ofNat (b2n (t < zkKfLive))) ∧
    (evalEmitColAt (d := d) pub w zkKfTable t "pz" = Fp61.ofNat (if t < zkKfLive then 64 * (t / 768) + t % 64 else 0)) ∧
    (evalEmitColAt (d := d) pub w zkKfTable t "fst" = Fp61.ofNat (b2n (t < zkKfLive && (t / 64) % 12 == 0))) ∧
    (evalEmitColAt (d := d) pub w zkKfTable t "lst" = Fp61.ofNat (b2n (t < zkKfLive && (t / 64) % 12 == 11))) ∧
    (evalEmitColAt (d := d) pub w zkKfTable t "nfst" = Fp61.ofNat (b2n (t < zkKfLive && (t / 64) % 12 != 0))) ∧
    (evalEmitColAt (d := d) pub w zkKfTable t "nlst" = Fp61.ofNat (b2n (t < zkKfLive && (t / 64) % 12 != 11))) ∧
    (evalEmitColAt (d := d) pub w zkKfTable t "rc" = Fp61.ofNat (if t < zkKfLive then zkRc12Bit ((t / 64) % 12) (t % 64) else 0)) ∧
    (evalEmitColAt (d := d) pub w zkKfTable t "cz_next" =
      Fp61.ofNat (if t < zkKfLive then 768 * (t / 768) + 64 * ((t / 64) % 12) + (t % 64 + 1) % 64 else 0)) := by
  have hMap : ∀ (f : Nat → Nat),
      Fp61.ofNat ((((List.range zkKfRows).map f)[t]?).getD 0) = Fp61.ofNat (f t) := fun f => by
    rw [List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some]
  refine ⟨rfl, hMap _, hMap _, hMap _, hMap _, hMap _, hMap _, hMap _, hMap _⟩

private theorem eval_kf_rz {d : CanonicalDescriptor} (pub w : TableAssignment) (t : Nat) (ht : t < zkKfRows)
    (l : Nat) (hl1 : 1 ≤ l) (hl2 : l < 25) :
    evalEmitColAt (d := d) pub w zkKfTable t s!"rz{l}" =
      Fp61.ofNat (if t < zkKfLive then 768 * (t / 768) + 64 * ((t / 64) % 12) + (t % 64 + zkRhoOf l) % 64 else 0) := by
  have hMap : ∀ (f : Nat → Nat),
      Fp61.ofNat ((((List.range zkKfRows).map f)[t]?).getD 0) = Fp61.ofNat (f t) := fun f => by
    rw [List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some]
  match l, hl1, hl2 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _
  | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ | 16, _, _
  | 17, _, _ | 18, _, _ | 19, _, _ | 20, _, _ | 21, _, _ | 22, _, _ | 23, _, _ | 24, _, _ =>
    exact hMap _
  | 0, h, _ | _ + 25, _, h => omega

private theorem eval_kf_wit {d : CanonicalDescriptor} (pub w : TableAssignment) (t : Nat) :
    (∀ l < 25, evalEmitColAt (d := d) pub w zkKfTable t s!"a{l}" = w "kf" s!"a{l}" t) ∧
    (∀ x < 5, evalEmitColAt (d := d) pub w zkKfTable t s!"c{x}" = w "kf" s!"c{x}" t) ∧
    (∀ x < 5, evalEmitColAt (d := d) pub w zkKfTable t s!"q{x}" = w "kf" s!"q{x}" t) ∧
    (∀ x < 5, evalEmitColAt (d := d) pub w zkKfTable t s!"r{x}" = w "kf" s!"r{x}" t) ∧
    (∀ x < 5, evalEmitColAt (d := d) pub w zkKfTable t s!"cp{x}" = w "kf" s!"cp{x}" t) ∧
    (∀ x < 5, evalEmitColAt (d := d) pub w zkKfTable t s!"d{x}" = w "kf" s!"d{x}" t) ∧
    (∀ l < 25, evalEmitColAt (d := d) pub w zkKfTable t s!"t{l}" = w "kf" s!"t{l}" t) ∧
    (∀ l < 25, evalEmitColAt (d := d) pub w zkKfTable t s!"b{l}" = w "kf" s!"b{l}" t) ∧
    (∀ l < 25, evalEmitColAt (d := d) pub w zkKfTable t s!"o{l}" = w "kf" s!"o{l}" t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl; match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _
    | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
    | _ + 25, h => omega
  · intro x hx; match x, hx with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | _ + 5, h => omega
  · intro x hx; match x, hx with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | _ + 5, h => omega
  · intro x hx; match x, hx with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | _ + 5, h => omega
  · intro x hx; match x, hx with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | _ + 5, h => omega
  · intro x hx; match x, hx with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | _ + 5, h => omega
  · intro l hl; match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _
    | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
    | _ + 25, h => omega
  · intro l hl; match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _
    | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
    | _ + 25, h => omega
  · intro l hl; match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
    | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _
    | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
    | _ + 25, h => omega

private theorem foldl_byte_bits (f : Nat → Bool) :
    (List.range 8).foldl (fun acc k => acc + (2 ^ k) * b2n (f k)) 0 = bitsNatSum f 8 := by
  have h : ∀ m, (List.range m).foldl (fun acc k => acc + (2 ^ k) * b2n (f k)) 0 = bitsNatSum f m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl
  exact h 8

private theorem eval_gate_at {d : CanonicalDescriptor} {pub w : TableAssignment} {tbl : EmitTable}
    {g : EmitPolyGate} (hTbl : d.tables.find? (fun t => t.name == g.table) = some tbl)
    (hG : polyGateSat d pub w g = true) {r : Nat} (hr : r < 1 <<< tbl.logRows) :
    evalEmitExpr (evalEmitColAt (d := d) pub w tbl r) g.expr = Fp61.ofNat 0 := by
  unfold polyGateSat at hG
  rw [hTbl] at hG
  exact beq_iff_eq.mp (List.all_eq_true.mp hG r (List.mem_range.mpr hr))

private theorem kf_perm_sound {d : CanonicalDescriptor} {pub w : TableAssignment}
    {byteTable liveCol byteCol : String}
    (hKblk : d.tables.find? (fun t => t.name == "kblk") = some zkKblkTable)
    (hKf : d.tables.find? (fun t => t.name == "kf") = some zkKfTable)
    (hGates : ∀ g ∈ zkCommitGates byteTable byteCol, polyGateSat d pub w g = true)
    (hBuses : ∀ b ∈ zkCommitBuses byteTable liveCol, linmemBusSat d pub w b = true)
    {p : Nat} (hp : p < zkSegMaxPerms) :
    let inBits : Nat → Bool := fun n =>
      let l := n / 64
      let z := n % 64
      decide (w "kblk" (if l < 17 then s!"in_{l}" else s!"prev_{l}") (64 * p + z) = Fp61.ofNat 1)
    let outBits : Nat → Bool := fun n =>
      decide (w "kblk" s!"out_{n / 64}" (64 * p + n % 64) = Fp61.ofNat 1)
    (∀ l < 25, ∀ z < 64,
      w "kblk" (if l < 17 then s!"in_{l}" else s!"prev_{l}") (64 * p + z) = fpOfBool (inBits (64 * l + z)) ∧
      w "kblk" s!"out_{l}" (64 * p + z) = fpOfBool (outBits (64 * l + z))) ∧
    (∀ n < 1600, outBits n = keccakP12Bits inBits n) := by
  -- Helper: extract booleanity of committed columns on `kblk` and `kf`.
  have hKblkPrevBool : ∀ r < zkKblkRows, ∀ l < 25,
      w "kblk" s!"prev_{l}" r = Fp61.ofNat 0 ∨ w "kblk" s!"prev_{l}" r = Fp61.ofNat 1 := by
    intro r hr l hl
    have hE := eval_mkBoolGate (eval_gate_at hKblk (hGates _ (mem_zkCommitGates_kblkPrev byteTable byteCol hl)) hr)
    rwa [(eval_kblk_col (d := d) pub w r).2.2.2.2.2.2.2.2.2.2.1 l hl] at hE
  have hKblkMsgBool : ∀ r < zkKblkRows, ∀ l < 17,
      w "kblk" s!"msg_{l}" r = Fp61.ofNat 0 ∨ w "kblk" s!"msg_{l}" r = Fp61.ofNat 1 := by
    intro r hr l hl
    have hE := eval_mkBoolGate (eval_gate_at hKblk (hGates _ (mem_zkCommitGates_kblkMsg byteTable byteCol hl)) hr)
    rwa [(eval_kblk_col (d := d) pub w r).2.2.2.2.2.2.2.2.2.2.2.1 l hl] at hE
  have hKblkOutBool : ∀ r < zkKblkRows, ∀ l < 25,
      w "kblk" s!"out_{l}" r = Fp61.ofNat 0 ∨ w "kblk" s!"out_{l}" r = Fp61.ofNat 1 := by
    intro r hr l hl
    have hE := eval_mkBoolGate (eval_gate_at hKblk (hGates _ (mem_zkCommitGates_kblkOut byteTable byteCol hl)) hr)
    rwa [(eval_kblk_col (d := d) pub w r).2.2.2.2.2.2.2.2.2.2.2.2.2 l hl] at hE
  have hKblkInBool : ∀ r < zkKblkRows, ∀ l < 25,
      w "kblk" (if l < 17 then s!"in_{l}" else s!"prev_{l}") r = Fp61.ofNat 0 ∨
      w "kblk" (if l < 17 then s!"in_{l}" else s!"prev_{l}") r = Fp61.ofNat 1 := by
    intro r hr l hl
    by_cases hl17 : l < 17
    · simp only [hl17, ↓reduceIte]
      have hE := LawfulCommRing.eq_of_sub_eq_zero
        (eval_gate_at hKblk (hGates _ (mem_zkCommitGates_kblkXor byteTable byteCol hl17)) hr)
      obtain ⟨bp, hbp⟩ := isBit_iff_exists_bool.mp (hKblkPrevBool r hr l hl)
      obtain ⟨bm, hbm⟩ := isBit_iff_exists_bool.mp (hKblkMsgBool r hr l hl17)
      have hC := eval_kblk_col (d := d) pub w r
      have hX := eval_xor2E (env := evalEmitColAt (d := d) pub w zkKblkTable r)
        (e₁ := .col s!"prev_{l}") (e₂ := .col s!"msg_{l}")
        (by rw [evalEmitExpr, hC.2.2.2.2.2.2.2.2.2.2.1 l hl]; exact hbp)
        (by rw [evalEmitExpr, hC.2.2.2.2.2.2.2.2.2.2.2.1 l hl17]; exact hbm)
      rw [evalEmitExpr, hC.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl17, hX] at hE
      exact isBit_iff_exists_bool.mpr ⟨bp ^^ bm, hE⟩
    · simp only [hl17, ↓reduceIte]
      exact hKblkPrevBool r hr l hl
  -- Booleanity of `kf` columns `a`, `c`, `q`, `r`, `cp`.
  have hKfABool : ∀ t < zkKfRows, ∀ l < 25,
      w "kf" s!"a{l}" t = Fp61.ofNat 0 ∨ w "kf" s!"a{l}" t = Fp61.ofNat 1 := by
    intro t ht l hl
    have hE := eval_mkBoolGate (eval_gate_at hKf (hGates _ (mem_zkCommitGates_kfA byteTable byteCol hl)) ht)
    rwa [(eval_kf_wit (d := d) pub w t).1 l hl] at hE
  have hKfCBool : ∀ t < zkKfRows, ∀ x < 5,
      w "kf" s!"c{x}" t = Fp61.ofNat 0 ∨ w "kf" s!"c{x}" t = Fp61.ofNat 1 := by
    intro t ht x hx
    have hE := eval_mkBoolGate (eval_gate_at hKf (hGates _ (mem_zkCommitGates_kfC byteTable byteCol hx)) ht)
    rwa [(eval_kf_wit (d := d) pub w t).2.1 x hx] at hE
  have hKfQBool : ∀ t < zkKfRows, ∀ x < 5,
      w "kf" s!"q{x}" t = Fp61.ofNat 0 ∨ w "kf" s!"q{x}" t = Fp61.ofNat 1 := by
    intro t ht x hx
    have hE := eval_mkBoolGate (eval_gate_at hKf (hGates _ (mem_zkCommitGates_kfQ byteTable byteCol hx)) ht)
    rwa [(eval_kf_wit (d := d) pub w t).2.2.1 x hx] at hE
  have hKfRBool : ∀ t < zkKfRows, ∀ x < 5,
      w "kf" s!"r{x}" t = Fp61.ofNat 0 ∨ w "kf" s!"r{x}" t = Fp61.ofNat 1 := by
    intro t ht x hx
    have hE := eval_mkBoolGate (eval_gate_at hKf (hGates _ (mem_zkCommitGates_kfR byteTable byteCol hx)) ht)
    rwa [(eval_kf_wit (d := d) pub w t).2.2.2.1 x hx] at hE
  have hKfCpBool : ∀ t < zkKfRows, ∀ x < 5,
      w "kf" s!"cp{x}" t = Fp61.ofNat 0 ∨ w "kf" s!"cp{x}" t = Fp61.ofNat 1 := by
    intro t ht x hx
    have hE := eval_mkBoolGate (eval_gate_at hKf (hGates _ (mem_zkCommitGates_kfCp byteTable byteCol hx)) ht)
    rwa [(eval_kf_wit (d := d) pub w t).2.2.2.2.1 x hx] at hE
  -- Bit extractors for each round `r < 12` of permutation `p`.
  let aBit (r : Nat) (n : Nat) : Bool :=
    decide (w "kf" s!"a{n / 64}" (768 * p + 64 * r + n % 64) = Fp61.ofNat 1)
  let oBit (r : Nat) (n : Nat) : Bool :=
    decide (w "kf" s!"o{n / 64}" (768 * p + 64 * r + n % 64) = Fp61.ofNat 1)
  have hAVal : ∀ r < 12, ∀ l < 25, ∀ z < 64,
      w "kf" s!"a{l}" (768 * p + 64 * r + z) = fpOfBool (aBit r (64 * l + z)) := by
    intro r hr l hl z hz
    have hRow : 768 * p + 64 * r + z < zkKfRows := by unfold zkKfRows zkKfLogRows zkSegMaxPerms at *; omega
    have hDiv : (64 * l + z) / 64 = l := by omega
    have hMod : (64 * l + z) % 64 = z := by omega
    rcases hKfABool _ hRow l hl with h0 | h1
    · simp only [aBit, hDiv, hMod, h0]; decide
    · simp only [aBit, hDiv, hMod, h1]; decide
  -- One round soundness on `kf` for any `r < 12`: `oBit r = roundB (aBit r) (zkRc12.getD r 0)`.
  have hOneRound : ∀ r < 12, ∀ l < 25, ∀ z < 64,
      w "kf" s!"o{l}" (768 * p + 64 * r + z) = fpOfBool (roundB (aBit r) (zkRc12.getD r 0) (64 * l + z)) := by
    intro r hr
    -- (a) Column parity `c[x][z] = parB (aBit r) x z`
    have hCPar : ∀ x < 5, ∀ z < 64,
        w "kf" s!"c{x}" (768 * p + 64 * r + z) = fpOfBool (parB (aBit r) x z) := by
      intro x hx z hz
      have hRow : 768 * p + 64 * r + z < zkKfRows := by unfold zkKfRows zkKfLogRows zkSegMaxPerms at *; omega
      have hE := LawfulCommRing.eq_of_sub_eq_zero
        (eval_gate_at hKf (hGates _ (mem_zkCommitGates_kfPar byteTable byteCol hx)) hRow)
      have hW := eval_kf_wit (d := d) pub w (768 * p + 64 * r + z)
      obtain ⟨bc, hbc⟩ := isBit_iff_exists_bool.mp (hKfCBool _ hRow x hx)
      obtain ⟨bq, hbq⟩ := isBit_iff_exists_bool.mp (hKfQBool _ hRow x hx)
      obtain ⟨br, hbr⟩ := isBit_iff_exists_bool.mp (hKfRBool _ hRow x hx)
      simp only [evalEmitExpr, evalEmitAdd, evalEmitMul, LawfulCommRing.add_zero, LawfulCommRing.mul_one,
        hW.1 x (by omega), hW.1 (x + 5) (by omega), hW.1 (x + 10) (by omega),
        hW.1 (x + 15) (by omega), hW.1 (x + 20) (by omega),
        hW.2.1 x hx, hW.2.2.1 x hx, hW.2.2.2.1 x hx,
        hAVal r hr x (by omega) z hz, hAVal r hr (x + 5) (by omega) z hz,
        hAVal r hr (x + 10) (by omega) z hz, hAVal r hr (x + 15) (by omega) z hz,
        hAVal r hr (x + 20) (by omega) z hz, hbc, hbq, hbr] at hE
      have hEqBool : bc = parB (aBit r) x z := by
        unfold parB kn
        revert hE
        cases aBit r (64 * x + z) <;> cases aBit r (64 * (x + 5) + z) <;>
        cases aBit r (64 * (x + 10) + z) <;> cases aBit r (64 * (x + 15) + z) <;>
        cases aBit r (64 * (x + 20) + z) <;> cases bc <;> cases bq <;> cases br <;> decide
      rw [hbc, hEqBool]
    -- (b) `kf_cprev`: `cp[x][z] = c[x][(z + 63) % 64]`
    have hCp : ∀ x < 5, ∀ z < 64,
        w "kf" s!"cp{x}" (768 * p + 64 * r + z) = fpOfBool (parB (aBit r) x ((z + 63) % 64)) := by
      intro x hx z hz
      have hSat := hBuses zkKfCprevBus (by simp [zkCommitBuses])
      obtain ⟨pushes, pops, hPush, hPop⟩ := linmem_some_of_sat hSat
      let popT : EmitLinMemTerm :=
        { op := "pop", table := "kf", multiplicity := .col "live",
          tuple := [.col "i", packCols (fun x => s!"cp{x}") 5] }
      have hPopT : popT ∈ zkKfCprevBus.terms := by simp [zkKfCprevBus, popT]
      obtain ⟨popTups, hPopCol⟩ := collectLinMemOp_term_some hPop popT hPopT
      let row := 768 * p + 64 * r + z
      have hRowLive : row < zkKfLive := by unfold zkKfLive zkSegMaxPerms at *; omega
      have hRowLt : row < zkKfRows := by unfold zkKfRows zkKfLogRows; unfold zkKfLive zkSegMaxPerms at hRowLive; omega
      let cpB : Nat → Bool := fun j => decide (w "kf" s!"cp{j}" row = Fp61.ofNat 1)
      have hCpB : ∀ j < 5, w "kf" s!"cp{j}" row = fpOfBool (cpB j) := by
        intro j hj; rcases hKfCpBool row hRowLt j hj with h | h <;> (dsimp only [cpB]; rw [h]; decide)
      have hPre := eval_kf_pre (d := d) pub w row hRowLt
      have hW := eval_kf_wit (d := d) pub w row
      have hInPop : [Fp61.ofNat row, Fp61.ofNat (bitsNatSum cpB 5)] ∈ pops := by
        rw [collectLinMemOp_mem hPop]
        refine ⟨popT, hPopT, rfl, popTups, hPopCol, ?_⟩
        rw [linmem_collect_mem hKf hPopCol]
        refine ⟨row, hRowLt, by simp [popT, evalEmitExpr, hPre.2.1, hRowLive, b2n], ?_⟩
        simp only [popT, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, hPre.1, List.cons.injEq, true_and, and_true]
        exact eval_packCols _ _ 5 cpB (fun j hj => by rw [hW.2.2.2.2.1 j hj, hCpB j hj])
      have hInPush := linmem_pop_mem_push hSat hPush hPop hInPop
      rw [collectLinMemOp_mem hPush] at hInPush
      obtain ⟨tm, htm, hto, ts, htc, htt⟩ := hInPush
      simp only [zkKfCprevBus, List.mem_cons, List.not_mem_nil, or_false] at htm
      rcases htm with rfl | rfl
      · rw [linmem_collect_mem hKf htc] at htt
        obtain ⟨ρ, hρ, hLiveρ, htEq⟩ := htt
        have hPreρ := eval_kf_pre (d := d) pub w ρ hρ
        have hρLive : ρ < zkKfLive := by
          simp only [evalEmitExpr, hPreρ.2.1] at hLiveρ
          match Nat.lt_or_ge ρ zkKfLive with
          | Or.inl h => exact h
          | Or.inr hGe =>
            have hF : ¬ (ρ < zkKfLive) := by omega
            simp [hF, b2n, fp61_zero_ne_one] at hLiveρ
        have hWρ := eval_kf_wit (d := d) pub w ρ
        let cBρ : Nat → Bool := fun j => decide (w "kf" s!"c{j}" ρ = Fp61.ofNat 1)
        have hCBρ : ∀ j < 5, w "kf" s!"c{j}" ρ = fpOfBool (cBρ j) := by
          intro j hj; rcases hKfCBool ρ hρ j hj with h | h <;> (dsimp only [cBρ]; rw [h]; decide)
        simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, hPreρ.2.2.2.2.2.2.2.2,
          hρLive, ↓reduceIte, List.cons.injEq, and_true] at htEq
        have hIdxEq : 768 * (ρ / 768) + 64 * ((ρ / 64) % 12) + (ρ % 64 + 1) % 64 = row :=
          fp61_ofNat_inj_lt (by unfold zkKfLive zkSegMaxPerms p61 at *; omega)
            (by unfold zkKfLive zkSegMaxPerms p61 at *; omega) htEq.1
        have hρEq : ρ = 768 * p + 64 * r + (z + 63) % 64 := by omega
        have hPackEq : Fp61.ofNat (bitsNatSum cBρ 5) = Fp61.ofNat (bitsNatSum cpB 5) := by
          rw [← eval_packCols (evalEmitColAt (d := d) pub w zkKfTable ρ) (fun j => s!"c{j}") 5 cBρ
            (fun j hj => by rw [hWρ.2.1 j hj, hCBρ j hj])]
          exact htEq.2
        have hBit := bitsNatSum_inj (by decide) hPackEq x hx
        rw [hCpB x hx, ← hBit, ← hCBρ x hx, hρEq]
        exact hCPar x hx ((z + 63) % 64) (by omega)
      · exact absurd hto (by decide)
    -- (c) `d[x][z] = dB (aBit r) x z`
    have hD : ∀ x < 5, ∀ z < 64,
        w "kf" s!"d{x}" (768 * p + 64 * r + z) = fpOfBool (dB (aBit r) x z) := by
      intro x hx z hz
      have hRow : 768 * p + 64 * r + z < zkKfRows := by unfold zkKfRows zkKfLogRows zkSegMaxPerms at *; omega
      have hE := LawfulCommRing.eq_of_sub_eq_zero
        (eval_gate_at hKf (hGates _ (mem_zkCommitGates_kfD byteTable byteCol hx)) hRow)
      have hW := eval_kf_wit (d := d) pub w (768 * p + 64 * r + z)
      have hX := eval_xor2E (env := evalEmitColAt (d := d) pub w zkKfTable (768 * p + 64 * r + z))
        (e₁ := .col s!"c{(x + 4) % 5}") (e₂ := .col s!"cp{(x + 1) % 5}")
        (by rw [evalEmitExpr, hW.2.1 _ (by omega)]; exact hCPar _ (by omega) z hz)
        (by rw [evalEmitExpr, hW.2.2.2.2.1 _ (by omega)]; exact hCp _ (by omega) z hz)
      rw [evalEmitExpr, hW.2.2.2.2.2.1 x hx, hX] at hE
      exact hE
    -- (d) `t[l][z] = thB (aBit r) l z`
    have hT : ∀ l < 25, ∀ z < 64,
        w "kf" s!"t{l}" (768 * p + 64 * r + z) = fpOfBool (thB (aBit r) l z) := by
      intro l hl z hz
      have hRow : 768 * p + 64 * r + z < zkKfRows := by unfold zkKfRows zkKfLogRows zkSegMaxPerms at *; omega
      have hE := LawfulCommRing.eq_of_sub_eq_zero
        (eval_gate_at hKf (hGates _ (mem_zkCommitGates_kfT byteTable byteCol hl)) hRow)
      have hW := eval_kf_wit (d := d) pub w (768 * p + 64 * r + z)
      have hX := eval_xor2E (env := evalEmitColAt (d := d) pub w zkKfTable (768 * p + 64 * r + z))
        (e₁ := .col s!"a{l}") (e₂ := .col s!"d{l % 5}")
        (by rw [evalEmitExpr, hW.1 l hl]; exact hAVal r hr l hl z hz)
        (by rw [evalEmitExpr, hW.2.2.2.2.2.1 _ (by omega)]; exact hD _ (by omega) z hz)
      rw [evalEmitExpr, hW.2.2.2.2.2.2.1 l hl, hX] at hE
      exact hE
    -- (e) `b[i][z] = eB (aBit r) i z` (`i = 0` via `kf_b0`, `1 ≤ i < 25` via `kf_rho`)
    have hB : ∀ i < 25, ∀ z < 64,
        w "kf" s!"b{i}" (768 * p + 64 * r + z) = fpOfBool (eB (aBit r) i z) := by
      intro i hi z hz
      let row := 768 * p + 64 * r + z
      have hRowLive : row < zkKfLive := by unfold zkKfLive zkSegMaxPerms at *; omega
      have hRowLt : row < zkKfRows := by unfold zkKfRows zkKfLogRows; unfold zkKfLive zkSegMaxPerms at hRowLive; omega
      by_cases hi0 : i = 0
      · subst hi0
        have hE := LawfulCommRing.eq_of_sub_eq_zero
          (eval_gate_at hKf (hGates _ (mem_zkCommitGates_kfB0 byteTable byteCol)) hRowLt)
        have hW := eval_kf_wit (d := d) pub w row
        have hWb0 : evalEmitColAt (d := d) pub w zkKfTable row "b0" = w "kf" "b0" row := hW.2.2.2.2.2.2.2.1 0 (by decide)
        have hWt0 : evalEmitColAt (d := d) pub w zkKfTable row "t0" = w "kf" "t0" row := hW.2.2.2.2.2.2.1 0 (by decide)
        rw [evalEmitExpr, evalEmitExpr, hWb0, hWt0] at hE
        change w "kf" "b0" row = _
        rw [hE]
        have hT0 : w "kf" "t0" row = fpOfBool (thB (aBit r) 0 z) := hT 0 (by decide) z hz
        rw [hT0]
        have he0 : eB (aBit r) 0 z = thB (aBit r) 0 z := by
          unfold eB piSrc rhoSrc keccakRho
          simp [Nat.mod_eq_of_lt hz]
        rw [he0]
      · have hSat := hBuses zkKfRhoBus (by simp [zkCommitBuses])
        obtain ⟨pushes, pops, hPush, hPop⟩ := linmem_some_of_sat hSat
        let idx := i - 1
        have hIdx : idx < 24 := by omega
        let popT : EmitLinMemTerm :=
          { op := "pop", table := "kf", multiplicity := .col "live",
            tuple := [.col "i", .const (piSrc i), .col s!"b{i}"] }
        have hPopT : popT ∈ zkKfRhoBus.terms := by
          simp only [zkKfRhoBus, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨idx, hIdx, by simp [popT, idx, show i - 1 + 1 = i by omega]⟩
        obtain ⟨popTups, hPopCol⟩ := collectLinMemOp_term_some hPop popT hPopT
        have hPre := eval_kf_pre (d := d) pub w row hRowLt
        have hW := eval_kf_wit (d := d) pub w row
        have hInPop : [Fp61.ofNat row, Fp61.ofNat (piSrc i), w "kf" s!"b{i}" row] ∈ pops := by
          rw [collectLinMemOp_mem hPop]
          refine ⟨popT, hPopT, rfl, popTups, hPopCol, ?_⟩
          rw [linmem_collect_mem hKf hPopCol]
          refine ⟨row, hRowLt, by simp [popT, evalEmitExpr, hPre.2.1, hRowLive, b2n], ?_⟩
          simp only [popT, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, hPre.1, hW.2.2.2.2.2.2.2.1 i hi]
        have hInPush := linmem_pop_mem_push hSat hPush hPop hInPop
        rw [collectLinMemOp_mem hPush] at hInPush
        obtain ⟨tm, htm, hto, ts, htc, htt⟩ := hInPush
        simp only [zkKfRhoBus, List.mem_append, List.mem_map, List.mem_range] at htm
        rcases htm with ⟨j, hj24, rfl⟩ | ⟨_, _, rfl⟩
        · rw [linmem_collect_mem hKf htc] at htt
          obtain ⟨ρ, hρ, hLiveρ, htEq⟩ := htt
          have hPreρ := eval_kf_pre (d := d) pub w ρ hρ
          have hρLive : ρ < zkKfLive := by
            simp only [evalEmitExpr, hPreρ.2.1] at hLiveρ
            match Nat.lt_or_ge ρ zkKfLive with
            | Or.inl h => exact h
            | Or.inr hGe =>
              have hF : ¬ (ρ < zkKfLive) := by omega
              simp [hF, b2n, fp61_zero_ne_one] at hLiveρ
          have hWρ := eval_kf_wit (d := d) pub w ρ
          have hRz := eval_kf_rz (d := d) pub w ρ hρ (j + 1) (by omega) (by omega)
          simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, hRz, hρLive, ↓reduceIte,
            hWρ.2.2.2.2.2.2.1 (j + 1) (by omega), List.cons.injEq, and_true] at htEq
          have hLaneEq : j + 1 = piSrc i := by
            have hpiLt : piSrc i < 25 := by unfold piSrc; omega
            exact fp61_ofNat_inj_lt (by unfold p61; omega) (by unfold p61; omega) htEq.2.1
          have hIdxEq : 768 * (ρ / 768) + 64 * ((ρ / 64) % 12) + (ρ % 64 + zkRhoOf (j + 1)) % 64 = row :=
            fp61_ofNat_inj_lt (by unfold zkKfLive zkSegMaxPerms p61 at *; omega)
              (by unfold zkKfLive zkSegMaxPerms p61 at *; omega) htEq.1
          have hRhoLt : zkRhoOf (piSrc i) < 64 := by unfold zkRhoOf; omega
          have hρEq : ρ = 768 * p + 64 * r + rhoSrc (piSrc i) z := by
            rw [hLaneEq] at hIdxEq
            unfold rhoSrc zkRhoOf at *
            omega
          rw [← htEq.2.2, hLaneEq, hρEq]
          exact hT (piSrc i) (by unfold piSrc; omega) (rhoSrc (piSrc i) z) (by unfold rhoSrc; omega)
        · dsimp only at hto; exact absurd hto (by decide)
    -- (f) `chi + iota`: `o[l][z] = roundB (aBit r) (zkRc12.getD r 0) (64 * l + z)`
    intro l hl z hz
    let row := 768 * p + 64 * r + z
    have hRowLive : row < zkKfLive := by unfold zkKfLive zkSegMaxPerms at *; omega
    have hRowLt : row < zkKfRows := by unfold zkKfRows zkKfLogRows; unfold zkKfLive zkSegMaxPerms at hRowLive; omega
    have hW := eval_kf_wit (d := d) pub w row
    have hDiv : (64 * l + z) / 64 = l := by omega
    have hMod : (64 * l + z) % 64 = z := by omega
    by_cases hl0 : l = 0
    · subst hl0
      have hE := LawfulCommRing.eq_of_sub_eq_zero
        (eval_gate_at hKf (hGates _ (mem_zkCommitGates_kfOut0 byteTable byteCol)) hRowLt)
      have hPre := eval_kf_pre (d := d) pub w row hRowLt
      have hRc : evalEmitExpr (evalEmitColAt (d := d) pub w zkKfTable row) (.col "rc") =
          fpOfBool ((zkRc12.getD r 0).toNat.testBit z) := by
        rw [evalEmitExpr, hPre.2.2.2.2.2.2.2.1]
        simp only [hRowLive, ↓reduceIte, zkRc12Bit, row,
          show (768 * p + 64 * r + z) / 64 % 12 = r by omega,
          show (768 * p + 64 * r + z) % 64 = z by omega]
        rfl
      have hChi := eval_chiE (env := evalEmitColAt (d := d) pub w zkKfTable row)
        (by have hw0 : evalEmitColAt (d := d) pub w zkKfTable row "b0" = w "kf" "b0" row := hW.2.2.2.2.2.2.2.1 0 (by decide)
            rw [evalEmitExpr, hw0]; exact hB 0 (by decide) z hz)
        (by have hw1 : evalEmitColAt (d := d) pub w zkKfTable row "b1" = w "kf" "b1" row := hW.2.2.2.2.2.2.2.1 1 (by decide)
            rw [evalEmitExpr, hw1]; exact hB 1 (by decide) z hz)
        (by have hw2 : evalEmitColAt (d := d) pub w zkKfTable row "b2" = w "kf" "b2" row := hW.2.2.2.2.2.2.2.1 2 (by decide)
            rw [evalEmitExpr, hw2]; exact hB 2 (by decide) z hz)
      have hOut := eval_xor2E hChi hRc
      have hWo0 : evalEmitColAt (d := d) pub w zkKfTable row "o0" = w "kf" "o0" row := hW.2.2.2.2.2.2.2.2 0 (by decide)
      rw [evalEmitExpr, hWo0, hOut] at hE
      change w "kf" "o0" row = _
      rw [hE]
      unfold roundB
      simp only [hDiv, hMod, ↓reduceIte]
    · let y := 5 * (l / 5)
      let i1 := (l + 1) % 5 + y
      let i2 := (l + 2) % 5 + y
      have hE := LawfulCommRing.eq_of_sub_eq_zero
        (eval_gate_at hKf (hGates _ (mem_zkCommitGates_kfOut byteTable byteCol (by omega) hl)) hRowLt)
      have hChi := eval_chiE (env := evalEmitColAt (d := d) pub w zkKfTable row)
        (by rw [evalEmitExpr, hW.2.2.2.2.2.2.2.1 l hl]; exact hB l hl z hz)
        (by rw [evalEmitExpr, hW.2.2.2.2.2.2.2.1 i1 (by omega)]; exact hB i1 (by omega) z hz)
        (by rw [evalEmitExpr, hW.2.2.2.2.2.2.2.1 i2 (by omega)]; exact hB i2 (by omega) z hz)
      rw [evalEmitExpr, hW.2.2.2.2.2.2.2.2 l hl, hChi] at hE
      rw [hE]
      simp [roundB, hDiv, hMod, hl0, y, i1, i2]
  -- Link `kblk_in`: `aBit 0 = inBits`.
  let inBits : Nat → Bool := fun n =>
    let l := n / 64; let z := n % 64
    decide (w "kblk" (if l < 17 then s!"in_{l}" else s!"prev_{l}") (64 * p + z) = Fp61.ofNat 1)
  let outBits : Nat → Bool := fun n =>
    decide (w "kblk" s!"out_{n / 64}" (64 * p + n % 64) = Fp61.ofNat 1)
  have hInOutBool : ∀ l < 25, ∀ z < 64,
      w "kblk" (if l < 17 then s!"in_{l}" else s!"prev_{l}") (64 * p + z) = fpOfBool (inBits (64 * l + z)) ∧
      w "kblk" s!"out_{l}" (64 * p + z) = fpOfBool (outBits (64 * l + z)) := by
    intro l hl z hz
    have hRow : 64 * p + z < zkKblkRows := by unfold zkKblkRows zkKblkLogRows zkSegMaxPerms at *; omega
    have hDiv : (64 * l + z) / 64 = l := by omega
    have hMod : (64 * l + z) % 64 = z := by omega
    constructor
    · rcases hKblkInBool _ hRow l hl with h | h <;> (dsimp only [inBits]; rw [hDiv, hMod, h]; decide)
    · rcases hKblkOutBool _ hRow l hl with h | h <;> (dsimp only [outBits]; rw [hDiv, hMod, h]; decide)
  have hRound0 : ∀ n < 1600, aBit 0 n = inBits n := by
    intro n hn
    let l := n / 64; let z := n % 64
    have hl : l < 25 := by omega
    have hz : z < 64 := Nat.mod_lt _ (by decide)
    have hSat := hBuses zkKblkInBus (by simp [zkCommitBuses])
    obtain ⟨pushes, pops, hPush, hPop⟩ := linmem_some_of_sat hSat
    let popT : EmitLinMemTerm :=
      { op := "pop", table := "kf", multiplicity := .col "fst",
        tuple := [.col "pz", packCols (fun l => s!"a{l}") 25] }
    have hPopT : popT ∈ zkKblkInBus.terms := by simp [zkKblkInBus, popT]
    obtain ⟨popTups, hPopCol⟩ := collectLinMemOp_term_some hPop popT hPopT
    let rowKf := 768 * p + z
    have hRowKfLive : rowKf < zkKfLive := by unfold zkKfLive zkSegMaxPerms at *; omega
    have hRowKfLt : rowKf < zkKfRows := by unfold zkKfRows zkKfLogRows; unfold zkKfLive zkSegMaxPerms at hRowKfLive; omega
    have hPre := eval_kf_pre (d := d) pub w rowKf hRowKfLt
    have hW := eval_kf_wit (d := d) pub w rowKf
    have hInPop : [Fp61.ofNat (64 * p + z), Fp61.ofNat (bitsNatSum (fun j => aBit 0 (64 * j + z)) 25)] ∈ pops := by
      rw [collectLinMemOp_mem hPop]
      refine ⟨popT, hPopT, rfl, popTups, hPopCol, ?_⟩
      rw [linmem_collect_mem hKf hPopCol]
      refine ⟨rowKf, hRowKfLt, ?_, ?_⟩
      · simp only [popT, evalEmitExpr, hPre.2.2.2.1, hRowKfLive, rowKf,
          show (768 * p + z) / 64 % 12 = 0 by omega, beq_self_eq_true, Bool.and_self, b2n]
        rfl
      · simp only [popT, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, hPre.2.2.1,
          hRowKfLive, ↓reduceIte, rowKf, show (768 * p + z) / 768 = p by omega,
          show (768 * p + z) % 64 = z by omega, List.cons.injEq, true_and, and_true]
        exact eval_packCols _ _ 25 _ (fun j hj => by
          rw [hW.1 j hj]; simpa [rowKf] using hAVal 0 (by decide) j hj z hz)
    have hInPush := linmem_pop_mem_push hSat hPush hPop hInPop
    rw [collectLinMemOp_mem hPush] at hInPush
    obtain ⟨tm, htm, hto, ts, htc, htt⟩ := hInPush
    simp only [zkKblkInBus, List.mem_cons, List.not_mem_nil, or_false] at htm
    rcases htm with rfl | rfl
    · rw [linmem_collect_mem hKblk htc] at htt
      obtain ⟨ρ, hρ, hLiveρ, htEq⟩ := htt
      have hK := eval_kblk_col (d := d) pub w ρ
      have hρLive : ρ < zkKblkLive := by
        simp only [evalEmitExpr, hK.2.1 hρ] at hLiveρ
        match Nat.lt_or_ge ρ zkKblkLive with
        | Or.inl h => exact h
        | Or.inr hGe =>
          have hF : ¬ (ρ < zkKblkLive) := by omega
          simp [hF, b2n, fp61_zero_ne_one] at hLiveρ
      simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, hK.1,
        List.cons.injEq, and_true] at htEq
      have hρEq : ρ = 64 * p + z :=
        fp61_ofNat_inj_lt (by unfold zkKblkLive zkSegMaxPerms p61 at *; omega)
          (by unfold zkKblkLive zkSegMaxPerms p61 at *; omega) htEq.1
      subst hρEq
      have hPack : evalEmitExpr (evalEmitColAt (d := d) pub w zkKblkTable (64 * p + z)) pack25KblkIn =
          Fp61.ofNat (bitsNatSum (fun j => inBits (64 * j + z)) 25) :=
        eval_pack25KblkIn _ _ (fun j hj => by
          by_cases hj17 : j < 17
          · simp only [hj17, ↓reduceIte, hK.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj17]
            simpa [hj17] using (hInOutBool j hj z hz).1
          · simp only [hj17, ↓reduceIte, hK.2.2.2.2.2.2.2.2.2.2.1 j hj]
            simpa [hj17] using (hInOutBool j hj z hz).1)
      rw [hPack] at htEq
      have hBit := bitsNatSum_inj (by decide) htEq.2 l hl
      simpa [l, z, show 64 * (n / 64) + n % 64 = n by omega] using hBit.symm
    · exact absurd hto (by decide)
  -- Link `kf_chain`: `aBit (r + 1) = oBit r` for `r + 1 < 12`.
  have hChain : ∀ r, r + 1 < 12 → ∀ n < 1600, aBit (r + 1) n = roundB (aBit r) (zkRc12.getD r 0) n := by
    intro r hr n hn
    let l := n / 64; let z := n % 64
    have hl : l < 25 := by omega
    have hz : z < 64 := Nat.mod_lt _ (by decide)
    have hSat := hBuses zkKfChainBus (by simp [zkCommitBuses])
    obtain ⟨pushes, pops, hPush, hPop⟩ := linmem_some_of_sat hSat
    let popT : EmitLinMemTerm :=
      { op := "pop", table := "kf", multiplicity := .col "nfst",
        tuple := [.col "i", packCols (fun j => s!"a{j}") 25] }
    have hPopT : popT ∈ zkKfChainBus.terms := by simp [zkKfChainBus, popT]
    obtain ⟨popTups, hPopCol⟩ := collectLinMemOp_term_some hPop popT hPopT
    let row1 := 768 * p + 64 * (r + 1) + z
    have hRow1Live : row1 < zkKfLive := by unfold zkKfLive zkSegMaxPerms at *; omega
    have hRow1Lt : row1 < zkKfRows := by unfold zkKfRows zkKfLogRows; unfold zkKfLive zkSegMaxPerms at hRow1Live; omega
    have hPre1 := eval_kf_pre (d := d) pub w row1 hRow1Lt
    have hW1 := eval_kf_wit (d := d) pub w row1
    have hInPop : [Fp61.ofNat row1, Fp61.ofNat (bitsNatSum (fun j => aBit (r + 1) (64 * j + z)) 25)] ∈ pops := by
      rw [collectLinMemOp_mem hPop]
      refine ⟨popT, hPopT, rfl, popTups, hPopCol, ?_⟩
      rw [linmem_collect_mem hKf hPopCol]
      refine ⟨row1, hRow1Lt, ?_, ?_⟩
      · have hModPos : ((768 * p + 64 * (r + 1) + z) / 64 % 12 != 0) = true := by
          rw [show (768 * p + 64 * (r + 1) + z) / 64 % 12 = r + 1 by omega]
          simp [bne_iff_ne]
        simp only [popT, evalEmitExpr, hPre1.2.2.2.2.2.1, row1, hRow1Live, decide_true, hModPos, Bool.and_self, b2n]
        rfl
      · simp only [popT, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, hPre1.1, List.cons.injEq, true_and, and_true]
        exact eval_packCols _ _ 25 _ (fun j hj => by rw [hW1.1 j hj]; exact hAVal (r + 1) hr j hj z hz)
    have hInPush := linmem_pop_mem_push hSat hPush hPop hInPop
    rw [collectLinMemOp_mem hPush] at hInPush
    obtain ⟨tm, htm, hto, ts, htc, htt⟩ := hInPush
    simp only [zkKfChainBus, List.mem_cons, List.not_mem_nil, or_false] at htm
    rcases htm with rfl | rfl
    · rw [linmem_collect_mem hKf htc] at htt
      obtain ⟨ρ, hρ, hNlstρ, htEq⟩ := htt
      have hPreρ := eval_kf_pre (d := d) pub w ρ hρ
      have hWρ := eval_kf_wit (d := d) pub w ρ
      simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, evalEmitAdd,
        hPreρ.1, LawfulCommRing.add_zero, List.cons.injEq, and_true] at htEq
      have hρEq : ρ = 768 * p + 64 * r + z := by
        have hρ4 : ρ < 4096 := hρ
        have hr4 : row1 < 4096 := hRow1Lt
        have := fp61_ofNat_inj_lt (by unfold p61; omega) (by unfold p61; omega)
          ((Fp61.ofNat_add_ring ρ 64).trans htEq.1)
        omega
      subst hρEq
      have hPack : evalEmitExpr (evalEmitColAt (d := d) pub w zkKfTable (768 * p + 64 * r + z))
          (packCols (fun j => s!"o{j}") 25) =
          Fp61.ofNat (bitsNatSum (fun j => roundB (aBit r) (zkRc12.getD r 0) (64 * j + z)) 25) :=
        eval_packCols _ _ 25 _ (fun j hj => by
          rw [hWρ.2.2.2.2.2.2.2.2 j hj]; exact hOneRound r (by omega) j hj z hz)
      rw [hPack] at htEq
      have hBit := bitsNatSum_inj (by decide) htEq.2 l hl
      simpa [l, z, show 64 * (n / 64) + n % 64 = n by omega] using hBit.symm
    · exact absurd hto (by decide)
  -- Link `kblk_out`: `outBits = roundB (aBit 11) (zkRc12.getD 11 0)`.
  have hOut11 : ∀ n < 1600, outBits n = roundB (aBit 11) (zkRc12.getD 11 0) n := by
    intro n hn
    let l := n / 64; let z := n % 64
    have hl : l < 25 := by omega
    have hz : z < 64 := Nat.mod_lt _ (by decide)
    have hSat := hBuses zkKblkOutBus (by simp [zkCommitBuses])
    obtain ⟨pushes, pops, hPush, hPop⟩ := linmem_some_of_sat hSat
    let popT : EmitLinMemTerm :=
      { op := "pop", table := "kblk", multiplicity := .col "live",
        tuple := [.col "i", packCols (fun j => s!"out_{j}") 25] }
    have hPopT : popT ∈ zkKblkOutBus.terms := by simp [zkKblkOutBus, popT]
    obtain ⟨popTups, hPopCol⟩ := collectLinMemOp_term_some hPop popT hPopT
    let rowK := 64 * p + z
    have hRowKLive : rowK < zkKblkLive := by unfold zkKblkLive zkSegMaxPerms at *; omega
    have hRowKLt : rowK < zkKblkRows := by unfold zkKblkRows zkKblkLogRows; unfold zkKblkLive zkSegMaxPerms at hRowKLive; omega
    have hK := eval_kblk_col (d := d) pub w rowK
    have hInPop : [Fp61.ofNat rowK, Fp61.ofNat (bitsNatSum (fun j => outBits (64 * j + z)) 25)] ∈ pops := by
      rw [collectLinMemOp_mem hPop]
      refine ⟨popT, hPopT, rfl, popTups, hPopCol, ?_⟩
      rw [linmem_collect_mem hKblk hPopCol]
      refine ⟨rowK, hRowKLt, by simp [popT, evalEmitExpr, hK.2.1 hRowKLt, hRowKLive, b2n], ?_⟩
      simp only [popT, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, hK.1, List.cons.injEq, true_and, and_true]
      exact eval_packCols _ _ 25 _ (fun j hj => by
        rw [hK.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj]; exact (hInOutBool j hj z hz).2)
    have hInPush := linmem_pop_mem_push hSat hPush hPop hInPop
    rw [collectLinMemOp_mem hPush] at hInPush
    obtain ⟨tm, htm, hto, ts, htc, htt⟩ := hInPush
    simp only [zkKblkOutBus, List.mem_cons, List.not_mem_nil, or_false] at htm
    rcases htm with rfl | rfl
    · rw [linmem_collect_mem hKf htc] at htt
      obtain ⟨ρ, hρ, hLstρ, htEq⟩ := htt
      have hPreρ := eval_kf_pre (d := d) pub w ρ hρ
      have hWρ := eval_kf_wit (d := d) pub w ρ
      have hρLst : ρ < zkKfLive ∧ (ρ / 64) % 12 = 11 := by
        simp only [evalEmitExpr, hPreρ.2.2.2.2.1] at hLstρ
        cases h1 : decide (ρ < zkKfLive) <;> cases h2 : ((ρ / 64) % 12 == 11)
        · simp [h1, h2, b2n, fp61_zero_ne_one] at hLstρ
        · simp [h1, h2, b2n, fp61_zero_ne_one] at hLstρ
        · simp [h1, h2, b2n, fp61_zero_ne_one] at hLstρ
        · exact ⟨of_decide_eq_true h1, beq_iff_eq.mp h2⟩
      simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, hPreρ.2.2.1,
        hρLst.1, ↓reduceIte, List.cons.injEq, and_true] at htEq
      have hPzEq : 64 * (ρ / 768) + ρ % 64 = 64 * p + z :=
        fp61_ofNat_inj_lt (by unfold zkKfLive zkSegMaxPerms p61 at *; omega)
          (by unfold zkKblkLive zkSegMaxPerms p61 at *; omega) htEq.1
      have hρEq : ρ = 768 * p + 64 * 11 + z := by omega
      subst hρEq
      have hPack : evalEmitExpr (evalEmitColAt (d := d) pub w zkKfTable (768 * p + 64 * 11 + z))
          (packCols (fun j => s!"o{j}") 25) =
          Fp61.ofNat (bitsNatSum (fun j => roundB (aBit 11) (zkRc12.getD 11 0) (64 * j + z)) 25) :=
        eval_packCols _ _ 25 _ (fun j hj => by
          rw [hWρ.2.2.2.2.2.2.2.2 j hj]; exact hOneRound 11 (by decide) j hj z hz)
      rw [hPack] at htEq
      have hBit := bitsNatSum_inj (by decide) htEq.2 l hl
      simpa [l, z, show 64 * (n / 64) + n % 64 = n by omega] using hBit.symm
    · exact absurd hto (by decide)
  -- Chain all 12 rounds together!
  refine ⟨hInOutBool, ?_⟩
  have hStep : ∀ (r : Nat) (hr : r + 1 < 12) (f : Nat → Bool),
      (∀ m < 1600, aBit r m = f m) →
      ∀ m < 1600, aBit (r + 1) m = roundB f (zkRc12.getD r 0) m := fun r hr f hf m hm =>
    (hChain r hr m hm).trans (roundB_congr hf _ m hm)
  have r1 := hStep 0 (by decide) _ hRound0
  have r2 := hStep 1 (by decide) _ r1
  have r3 := hStep 2 (by decide) _ r2
  have r4 := hStep 3 (by decide) _ r3
  have r5 := hStep 4 (by decide) _ r4
  have r6 := hStep 5 (by decide) _ r5
  have r7 := hStep 6 (by decide) _ r6
  have r8 := hStep 7 (by decide) _ r7
  have r9 := hStep 8 (by decide) _ r8
  have r10 := hStep 9 (by decide) _ r9
  have r11 := hStep 10 (by decide) _ r10
  intro n hn
  have hFin := (hOut11 n hn).trans (roundB_congr r11 (zkRc12.getD 11 0) n hn)
  unfold keccakP12Bits
  simp only [zkRc12, List.foldl_cons, List.foldl_nil]
  simp only [zkRc12, List.getD_cons_zero, List.getD_cons_succ] at hFin
  exact hFin

/-- Generic in-circuit `TurboSHAKE256` segment commitment soundness: if a descriptor satisfies
    `zkCommitGates` and `zkCommitBuses` over a byte table `bt` (`logBytes` rows) and `kblk` / `kf`,
    then for every valid public segment layout `sp` with 32-byte commitment `commit`, the raw bytes
    of `sp` in `bt` commit to `commit` under the 32-byte blinding salt in `kblk` block `sp.blk0`. -/
theorem zkSegmentBinding_sound
    {d : CanonicalDescriptor} {pub w : TableAssignment}
    {bt : EmitTable} {byteTable liveCol byteCol : String}
    (hBt : d.tables.find? (fun t => t.name == byteTable) = some bt)
    (hKblk : d.tables.find? (fun t => t.name == "kblk") = some zkKblkTable)
    (hKf : d.tables.find? (fun t => t.name == "kf") = some zkKfTable)
    (hColLive : ∀ r, evalEmitColAt (d := d) pub w bt r liveCol = pub byteTable liveCol r)
    (hColByte : ∀ r, evalEmitColAt (d := d) pub w bt r byteCol = w byteTable byteCol r)
    (hColZ0 : ∀ r, evalEmitColAt (d := d) pub w bt r "seg_z0" = pub byteTable "seg_z0" r)
    (hColLane : ∀ r, evalEmitColAt (d := d) pub w bt r "seg_lane" = pub byteTable "seg_lane" r)
    (hColBit : ∀ r, ∀ k < 8, evalEmitColAt (d := d) pub w bt r s!"b{k}" = w byteTable s!"b{k}" r)
    (hGates : ∀ g ∈ zkCommitGates byteTable byteCol, polyGateSat d pub w g = true)
    (hBuses : ∀ b ∈ zkCommitBuses byteTable liveCol, linmemBusSat d pub w b = true)
    {sp : SegSpanSpec} {commit : List Nat}
    (hLay : ValidSegLayout byteTable liveCol (1 <<< bt.logRows) pub sp commit) :
    let spanBytes := (List.range sp.len).map fun o => (w byteTable byteCol (sp.start + o)).val
    zkSegmentCommit spanBytes (extractKblkSalt w sp.blk0) = commit := by
  let spanBytes := (List.range sp.len).map fun o => (w byteTable byteCol (sp.start + o)).val
  let salt := extractKblkSalt w sp.blk0
  let msg : List UInt8 := (salt ++ spanBytes).map UInt8.ofNat
  have hMsgLen : msg.length = zkSegSaltBytes + sp.len := by simp [msg, salt, extractKblkSalt, spanBytes]
  -- 1. On `tok`, every row `r < N` has boolean bits `b0..b7` reconstructing `byte` (`< 256`).
  have hTokBitBool : ∀ r < 1 <<< bt.logRows, ∀ k < 8,
      w byteTable s!"b{k}" r = Fp61.ofNat 0 ∨ w byteTable s!"b{k}" r = Fp61.ofNat 1 := by
    intro r hr k hk
    have hE := eval_mkBoolGate (eval_gate_at hBt (hGates _ (mem_zkCommitGates_tokBit byteTable byteCol hk)) hr)
    rwa [hColBit r k hk] at hE
  have hTokBitEq : ∀ r < 1 <<< bt.logRows, ∀ k < 8,
      w byteTable s!"b{k}" r = fpOfBool ((w byteTable byteCol r).val.testBit k) := by
    intro r hr k hk
    let bf : Nat → Bool := fun j => decide (w byteTable s!"b{j}" r = Fp61.ofNat 1)
    have hbf : ∀ j < 8, w byteTable s!"b{j}" r = fpOfBool (bf j) := by
      intro j hj; rcases hTokBitBool r hr j hj with h | h <;> (dsimp only [bf]; rw [h]; decide)
    have hE := LawfulCommRing.eq_of_sub_eq_zero
      (eval_gate_at hBt (hGates _ (mem_zkCommitGates_tokByte byteTable byteCol)) hr)
    have hP := eval_packCols (evalEmitColAt (d := d) pub w bt r) (fun j => s!"b{j}") 8 bf
      (fun j hj => by rw [hColBit r j hj, hbf j hj])
    rw [evalEmitExpr, hColByte r, hP] at hE
    have hVal : (w byteTable byteCol r).val = bitsNatSum bf 8 := by
      have hv := congrArg Fp61.val hE
      have hlt : bitsNatSum bf 8 < p61 := Nat.lt_trans (bitsNatSum_lt bf 8) (by decide : 2 ^ 8 < p61)
      simpa [Fp61.ofNat, Nat.mod_eq_of_lt hlt] using hv
    rw [hbf k hk, hVal, bitsNatSum_testBit bf 8 k hk]
  -- 2. On `kblk`, extract booleanity of `msg` and `prev` and `out`.
  have hKblkMsgBool : ∀ r < zkKblkRows, ∀ l < 17,
      w "kblk" s!"msg_{l}" r = Fp61.ofNat 0 ∨ w "kblk" s!"msg_{l}" r = Fp61.ofNat 1 := by
    intro r hr l hl
    have hE := eval_mkBoolGate (eval_gate_at hKblk (hGates _ (mem_zkCommitGates_kblkMsg byteTable byteCol hl)) hr)
    rwa [(eval_kblk_col (d := d) pub w r).2.2.2.2.2.2.2.2.2.2.2.1 l hl] at hE
  have hKblkPrevBool : ∀ r < zkKblkRows, ∀ l < 25,
      w "kblk" s!"prev_{l}" r = Fp61.ofNat 0 ∨ w "kblk" s!"prev_{l}" r = Fp61.ofNat 1 := by
    intro r hr l hl
    have hE := eval_mkBoolGate (eval_gate_at hKblk (hGates _ (mem_zkCommitGates_kblkPrev byteTable byteCol hl)) hr)
    rwa [(eval_kblk_col (d := d) pub w r).2.2.2.2.2.2.2.2.2.2.1 l hl] at hE
  have hKblkOutBool : ∀ r < zkKblkRows, ∀ l < 25,
      w "kblk" s!"out_{l}" r = Fp61.ofNat 0 ∨ w "kblk" s!"out_{l}" r = Fp61.ofNat 1 := by
    intro r hr l hl
    have hE := eval_mkBoolGate (eval_gate_at hKblk (hGates _ (mem_zkCommitGates_kblkOut byteTable byteCol hl)) hr)
    rwa [(eval_kblk_col (d := d) pub w r).2.2.2.2.2.2.2.2.2.2.2.2.2 l hl] at hE
  -- 3. For every block `b < zkSegNumBlocks sp.len`, `l < 17`, `z < 64`, `msg_{l}[row]` matches the
  --    exact `TurboSHAKE256` padded block byte bit of `msg = salt ‖ spanBytes`.
  let blockByte (b pos : Nat) : UInt8 :=
    let gPos := 136 * b + pos
    if gPos < msg.length then msg.getD gPos 0
    else (if gPos == msg.length then zkCallTreeDomain else 0) ^^^ (if pos == 135 then 0x80 else 0)
  have hMsgBit : ∀ b < zkSegNumBlocks sp.len, ∀ l < 17, ∀ z < 64,
      w "kblk" s!"msg_{l}" (64 * (sp.blk0 + b) + z) =
        fpOfBool ((blockByte b (8 * l + z / 8)).toNat.testBit (z % 8)) := by
    intro b hb l hl z hz
    let row := 64 * (sp.blk0 + b) + z
    have hRowLt : row < zkKblkRows := by
      have := hLay.in_perm; unfold zkKblkRows zkKblkLogRows zkSegMaxPerms at *; omega
    let pos := 8 * l + z / 8
    let gPos := 136 * b + pos
    by_cases hSalt : gPos < zkSegSaltBytes
    · -- Salt byte (`b = 0`, `l < 4`): matches `extractKblkSalt w sp.blk0`.
      have hb0 : b = 0 := by unfold zkSegSaltBytes at hSalt; omega
      subst hb0
      have hpos32 : pos < 32 := by unfold zkSegSaltBytes at hSalt; omega
      have hMsgG : blockByte 0 pos = UInt8.ofNat (salt.getD pos 0) := by
        simp only [blockByte, Nat.mul_zero, Nat.zero_add, hMsgLen,
          show pos < zkSegSaltBytes + sp.len by unfold zkSegSaltBytes; omega, ↓reduceIte, msg]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_left (by simp [salt, extractKblkSalt]; exact hpos32)]
        have hGet : salt[pos]? = some (salt.getD pos 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [salt, extractKblkSalt]; exact hpos32)]
          rfl
        rw [hGet]; rfl
      rw [hMsgG]
      let f : Nat → Bool := fun k => decide (w "kblk" s!"msg_{l}" (64 * sp.blk0 + 8 * (z / 8) + k) = Fp61.ofNat 1)
      have hf : ∀ k < 8, w "kblk" s!"msg_{l}" (64 * sp.blk0 + 8 * (z / 8) + k) = fpOfBool (f k) := by
        intro k hk
        have hrk : 64 * sp.blk0 + 8 * (z / 8) + k < zkKblkRows := by
          have := hLay.in_perm; unfold zkKblkRows zkKblkLogRows zkSegMaxPerms at *; omega
        rcases hKblkMsgBool _ hrk l hl with h | h <;> (dsimp only [f]; rw [h]; decide)
      have hSaltVal : salt.getD pos 0 = bitsNatSum f 8 := by
        rw [List.getD_eq_getElem?_getD]
        dsimp only [salt, extractKblkSalt]
        unfold zkSegSaltBytes
        rw [List.getElem?_map, List.getElem?_range hpos32]
        simp only [Option.map_some, Option.getD_some]
        rw [show pos / 8 = l by omega, show pos % 8 = z / 8 by omega, ← foldl_byte_bits f]
        have hFold : ∀ (ks : List Nat) (acc : Nat), (∀ k ∈ ks, k < 8) →
            ks.foldl (fun acc k => acc + 2 ^ k * (w "kblk" s!"msg_{l}" (64 * sp.blk0 + 8 * (z / 8) + k)).val) acc =
            ks.foldl (fun acc k => acc + 2 ^ k * b2n (f k)) acc := by
          intro ks acc hks
          induction ks generalizing acc with
          | nil => rfl
          | cons k ks' ih =>
            simp only [List.foldl_cons]
            have hkv : (w "kblk" s!"msg_{l}" (64 * sp.blk0 + 8 * (z / 8) + k)).val = b2n (f k) := by
              rw [hf k (hks k List.mem_cons_self)]
              cases f k <;> rfl
            rw [hkv]
            exact ih _ (fun j hj => hks j (List.mem_cons_of_mem _ hj))
        exact hFold (List.range 8) 0 (fun k hk => List.mem_range.mp hk)
      have hlt256 : bitsNatSum f 8 < 256 := bitsNatSum_lt f 8
      rw [hSaltVal, show (UInt8.ofNat (bitsNatSum f 8)).toNat = bitsNatSum f 8 % 256 by rfl,
        Nat.mod_eq_of_lt hlt256, bitsNatSum_testBit f 8 (z % 8) (Nat.mod_lt _ (by decide))]
      have hzEq : 64 * (sp.blk0 + 0) + z = 64 * sp.blk0 + 8 * (z / 8) + z % 8 := by omega
      rw [hzEq]
      exact hf (z % 8) (Nat.mod_lt _ (by decide))
    · by_cases hBody : gPos < zkSegSaltBytes + sp.len
      · -- Message byte: popped via `seg_bits` from `tok`.
        let o := gPos - zkSegSaltBytes
        have ho : o < sp.len := by omega
        have hSat := hBuses (zkSegBitsBus byteTable liveCol) (by simp [zkCommitBuses])
        obtain ⟨pushes, pops, hPush, hPop⟩ := linmem_some_of_sat hSat
        let popT : EmitLinMemTerm :=
          { op := "pop", table := "kblk", multiplicity := .col s!"pop_{l}",
            tuple := [.col "i", .const l, .col s!"msg_{l}"] }
        have hPopT : popT ∈ (zkSegBitsBus byteTable liveCol).terms := by
          simp only [zkSegBitsBus, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨l, hl, rfl⟩
        obtain ⟨popTups, hPopCol⟩ := collectLinMemOp_term_some hPop popT hPopT
        have hK := eval_kblk_col (d := d) pub w row
        have hPopMul : evalEmitExpr (evalEmitColAt (d := d) pub w zkKblkTable row) (.col s!"pop_{l}") = Fp61.ofNat 1 := by
          rw [evalEmitExpr, hK.2.2.2.2.2.2.1 l hl, hLay.pop_on b hb l hl z hz]
          simp [show zkSegSaltBytes ≤ zkSegRate * b + 8 * l + z / 8 ∧ zkSegRate * b + 8 * l + z / 8 < zkSegSaltBytes + sp.len by
            unfold zkSegRate; omega]
        have hInPop : [Fp61.ofNat row, Fp61.ofNat l, w "kblk" s!"msg_{l}" row] ∈ pops := by
          rw [collectLinMemOp_mem hPop]
          refine ⟨popT, hPopT, rfl, popTups, hPopCol, ?_⟩
          rw [linmem_collect_mem hKblk hPopCol]
          refine ⟨row, hRowLt, hPopMul, ?_⟩
          simp only [popT, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, hK.1,
            hK.2.2.2.2.2.2.2.2.2.2.2.1 l hl]
        have hInPush := linmem_pop_mem_push hSat hPush hPop hInPop
        rw [collectLinMemOp_mem hPush] at hInPush
        obtain ⟨tm, htm, hto, ts, htc, htt⟩ := hInPush
        simp only [zkSegBitsBus, List.mem_append, List.mem_map, List.mem_range] at htm
        rcases htm with ⟨k, hk8, rfl⟩ | ⟨_, _, rfl⟩
        · rw [linmem_collect_mem hBt htc] at htt
          obtain ⟨r, hr, hLiveR, htEq⟩ := htt
          simp only [evalEmitExpr, hColLive r] at hLiveR
          simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, evalEmitAdd,
            hColZ0 r, hColLane r, hColBit r k hk8, LawfulCommRing.add_zero, List.cons.injEq, and_true] at htEq
          have hUniq := hLay.route_unique r hr hLiveR k hk8 o ho (z % 8) (Nat.mod_lt _ (by decide))
          have hEqG : zkSegSaltBytes + o = gPos := by omega
          have hDivG : gPos / zkSegRate = b := by unfold zkSegRate; omega
          have hModG : gPos % zkSegRate = pos := by unfold zkSegRate; omega
          have hPosDiv : pos / 8 = l := by omega
          have hPosMod : pos % 8 = z / 8 := by omega
          have hRowEq : 64 * (sp.blk0 + (zkSegSaltBytes + o) / zkSegRate) + 8 * ((zkSegSaltBytes + o) % zkSegRate % 8) + z % 8 = row := by
            rw [hEqG, hDivG, hModG, hPosMod]; omega
          have hLaneEq : (zkSegSaltBytes + o) % zkSegRate / 8 = l := by rw [hEqG, hModG, hPosDiv]
          obtain ⟨hrEq, hkEq⟩ := hUniq (hRowEq.symm ▸ htEq.1) (hLaneEq.symm ▸ htEq.2.1)
          subst hrEq; subst hkEq
          rw [← htEq.2.2, hTokBitEq (sp.start + o) hr (z % 8) (Nat.mod_lt _ (by decide))]
          have hMsgG : blockByte b pos = UInt8.ofNat (w byteTable byteCol (sp.start + o)).val := by
            have hBody' : 136 * b + pos < zkSegSaltBytes + sp.len := hBody
            have ho' : 136 * b + pos - zkSegSaltBytes < sp.len := ho
            simp only [blockByte, hMsgLen, hBody', ↓reduceIte, msg]
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_append_right (by simp [salt, extractKblkSalt]; unfold zkSegSaltBytes at hSalt ⊢; omega)]
            simp only [salt, extractKblkSalt, List.length_map, List.length_range, spanBytes,
              List.getElem?_map, List.getElem?_range ho', Option.map_some, Option.getD_some]
            rfl
          have hz8 : z % 8 < 8 := Nat.mod_lt z (by decide)
          rw [hMsgG, show (UInt8.ofNat (w byteTable byteCol (sp.start + o)).val).toNat =
              (w byteTable byteCol (sp.start + o)).val % (2 ^ 8) by rfl,
            Nat.testBit_mod_two_pow, decide_eq_true hz8, Bool.true_and]
        · dsimp only at hto; exact absurd hto (by decide)
      · -- Padding byte: forced by `kblk_pad_{l}`.
        have hGe : zkSegSaltBytes + sp.len ≤ gPos := by omega
        have hE := eval_gate_at hKblk (hGates _ (mem_zkCommitGates_kblkPad byteTable byteCol hl)) hRowLt
        have hK := eval_kblk_col (d := d) pub w row
        simp only [evalEmitExpr, evalEmitMul, LawfulCommRing.mul_one,
          hK.2.2.2.2.2.2.2.1 l hl, hK.2.2.2.2.2.2.2.2.1 l hl, hK.2.2.2.2.2.2.2.2.2.2.2.1 l hl] at hE
        rw [hLay.pad_on b hb l hl z hz, hLay.padv_on b hb l hl z hz (by unfold zkSegRate; omega)] at hE
        simp only [show zkSegSaltBytes + sp.len ≤ zkSegRate * b + 8 * l + z / 8 by unfold zkSegRate; omega,
          ↓reduceIte, fp61_one_mul] at hE
        have hEq := LawfulCommRing.eq_of_sub_eq_zero hE
        rw [hEq]
        have hBlkEq : blockByte b pos = zkPadByte (zkSegSaltBytes + sp.len) b pos := by
          have hBody' : ¬ (136 * b + pos < zkSegSaltBytes + sp.len) := hBody
          simp only [blockByte, hMsgLen, hBody', ↓reduceIte, zkPadByte]
        rw [hBlkEq]; rfl
  -- 4. Block-by-block sponge state induction across `b = 0 .. zkSegNumBlocks sp.len - 1`.
  let spongeAt (m : Nat) : KeccakState :=
    (List.range m).foldl (fun st b => Dsig.Emit.keccakP12 (xorBlockKs st (blockByte b))) {}
  have hBlockInd : ∀ m, 1 ≤ m → m ≤ zkSegNumBlocks sp.len →
      ∀ n < 1600,
        w "kblk" s!"out_{n / 64}" (64 * (sp.blk0 + (m - 1)) + n % 64) =
          fpOfBool (ksBit (spongeAt m) n) := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      -- Prove `prev` of block `m` equals `spongeAt m`, then `in = xorBlock`, then `out = keccakP12`!
      have hb : m < zkSegNumBlocks sp.len := by omega
      have hPermLt : sp.blk0 + m < zkSegMaxPerms := by have := hLay.in_perm; omega
      have hPrevEq : ∀ l < 25, ∀ z < 64,
          w "kblk" s!"prev_{l}" (64 * (sp.blk0 + m) + z) = fpOfBool (ksBit (spongeAt m) (64 * l + z)) := by
        cases m with
        | zero =>
          intro l hl z hz
          have hRowLt : 64 * (sp.blk0 + 0) + z < zkKblkRows := by
            unfold zkKblkRows zkKblkLogRows zkSegMaxPerms at *; omega
          have hE := eval_gate_at hKblk (hGates _ (mem_zkCommitGates_kblkFirst byteTable byteCol hl)) hRowLt
          have hK := eval_kblk_col (d := d) pub w (64 * sp.blk0 + z)
          simp only [Nat.add_zero] at hE
          simp only [evalEmitExpr, evalEmitMul, LawfulCommRing.mul_one, hK.2.2.1,
            hK.2.2.2.2.2.2.2.2.2.2.1 l hl] at hE
          rw [hLay.first_blk_on z hz, fp61_one_mul] at hE
          have hZeroKs : ksBit (spongeAt 0) (64 * l + z) = false := by
            simp only [spongeAt, List.range_zero, List.foldl_nil, ksBit,
              show (64 * l + z) / 64 = l by omega]
            match l, hl with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
            | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _
            | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => simp [getLaneKs]
            | _ + 25, h => omega
          rw [Nat.add_zero, hE, hZeroKs]; rfl
        | succ m' =>
          intro l hl z hz
          have hPrevOut := ih (by omega) (by omega)
          have hSat := hBuses zkKblkChainBus (by simp [zkCommitBuses])
          obtain ⟨pushes, pops, hPush, hPop⟩ := linmem_some_of_sat hSat
          let popT : EmitLinMemTerm :=
            { op := "pop", table := "kblk", multiplicity := .col "is_chain_dst",
              tuple := [.col "i", packCols (fun j => s!"prev_{j}") 25] }
          have hPopT : popT ∈ zkKblkChainBus.terms := by simp [zkKblkChainBus, popT]
          obtain ⟨popTups, hPopCol⟩ := collectLinMemOp_term_some hPop popT hPopT
          let row1 := 64 * (sp.blk0 + (m' + 1)) + z
          have hRow1Lt : row1 < zkKblkRows := by unfold zkKblkRows zkKblkLogRows zkSegMaxPerms at *; omega
          have hK1 := eval_kblk_col (d := d) pub w row1
          let pB : Nat → Bool := fun j => decide (w "kblk" s!"prev_{j}" row1 = Fp61.ofNat 1)
          have hpB : ∀ j < 25, w "kblk" s!"prev_{j}" row1 = fpOfBool (pB j) := by
            intro j hj; rcases hKblkPrevBool row1 hRow1Lt j hj with h | h <;> (dsimp only [pB]; rw [h]; decide)
          have hInPop : [Fp61.ofNat row1, Fp61.ofNat (bitsNatSum pB 25)] ∈ pops := by
            rw [collectLinMemOp_mem hPop]
            refine ⟨popT, hPopT, rfl, popTups, hPopCol, ?_⟩
            rw [linmem_collect_mem hKblk hPopCol]
            refine ⟨row1, hRow1Lt, by rw [evalEmitExpr, hK1.2.2.2.2.1, hLay.chain_dst_on (m' + 1) (by omega) hb z hz], ?_⟩
            simp only [popT, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, hK1.1, List.cons.injEq, true_and, and_true]
            exact eval_packCols _ _ 25 pB (fun j hj => by rw [hK1.2.2.2.2.2.2.2.2.2.2.1 j hj, hpB j hj])
          have hInPush := linmem_pop_mem_push hSat hPush hPop hInPop
          rw [collectLinMemOp_mem hPush] at hInPush
          obtain ⟨tm, htm, hto, ts, htc, htt⟩ := hInPush
          simp only [zkKblkChainBus, List.mem_cons, List.not_mem_nil, or_false] at htm
          rcases htm with rfl | rfl
          · rw [linmem_collect_mem hKblk htc] at htt
            obtain ⟨ρ, hρ, _, htEq⟩ := htt
            have hKρ := eval_kblk_col (d := d) pub w ρ
            simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, evalEmitAdd,
              hKρ.1, LawfulCommRing.add_zero, List.cons.injEq, and_true] at htEq
            have hρEq : ρ = 64 * (sp.blk0 + m') + z := by
              have hρ5 : ρ < 512 := hρ
              have hr5 : row1 < 512 := hRow1Lt
              have := fp61_ofNat_inj_lt (by unfold p61; omega) (by unfold p61; omega)
                ((Fp61.ofNat_add_ring ρ 64).trans htEq.1)
              omega
            subst hρEq
            have hPack : evalEmitExpr (evalEmitColAt (d := d) pub w zkKblkTable (64 * (sp.blk0 + m') + z))
                (packCols (fun j => s!"out_{j}") 25) =
                Fp61.ofNat (bitsNatSum (fun j => ksBit (spongeAt (m' + 1)) (64 * j + z)) 25) :=
              eval_packCols _ _ 25 _ (fun j hj => by
                rw [hKρ.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj]
                have ho := hPrevOut (64 * j + z) (by omega)
                rwa [show (64 * j + z) / 64 = j by omega, show (64 * j + z) % 64 = z by omega,
                  Nat.add_sub_cancel] at ho)
            rw [hPack] at htEq
            have hBit := bitsNatSum_inj (by decide) htEq.2 l hl
            rw [hpB l hl, ← hBit]
          · exact absurd hto (by decide)
      -- Now apply `kf_perm_sound` to block `sp.blk0 + m`!
      obtain ⟨hInOutB, hPermEq⟩ := kf_perm_sound hKblk hKf hGates hBuses hPermLt
      have hInMatch : ∀ n < 1600,
          decide (w "kblk" (if n / 64 < 17 then s!"in_{n / 64}" else s!"prev_{n / 64}")
            (64 * (sp.blk0 + m) + n % 64) = Fp61.ofNat 1) =
          ksBit (xorBlockKs (spongeAt m) (blockByte m)) n := by
        intro n hn
        let l := n / 64; let z := n % 64
        have hl : l < 25 := by omega
        have hz : z < 64 := Nat.mod_lt _ (by decide)
        have hRowLt : 64 * (sp.blk0 + m) + z < zkKblkRows := by
          unfold zkKblkRows zkKblkLogRows zkSegMaxPerms at *; omega
        have hXorKs := ksBit_xorBlockKs (spongeAt m) (blockByte m) l z hl hz
        rw [show 64 * l + z = n by omega] at hXorKs
        rw [hXorKs]
        apply fpOfBool_inj
        rw [show fpOfBool (decide (w "kblk" (if l < 17 then s!"in_{l}" else s!"prev_{l}")
            (64 * (sp.blk0 + m) + z) = Fp61.ofNat 1)) =
            w "kblk" (if l < 17 then s!"in_{l}" else s!"prev_{l}") (64 * (sp.blk0 + m) + z) by
          have hIO := (hInOutB l hl z hz).1
          dsimp only at hIO
          rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega] at hIO
          exact hIO.symm]
        by_cases hl17 : l < 17
        · simp only [hl17, ↓reduceIte]
          have hE := LawfulCommRing.eq_of_sub_eq_zero
            (eval_gate_at hKblk (hGates _ (mem_zkCommitGates_kblkXor byteTable byteCol hl17)) hRowLt)
          have hK := eval_kblk_col (d := d) pub w (64 * (sp.blk0 + m) + z)
          have hX := eval_xor2E (env := evalEmitColAt (d := d) pub w zkKblkTable (64 * (sp.blk0 + m) + z))
            (by rw [evalEmitExpr, hK.2.2.2.2.2.2.2.2.2.2.1 l hl]; exact hPrevEq l hl z hz)
            (by rw [evalEmitExpr, hK.2.2.2.2.2.2.2.2.2.2.2.1 l hl17]; exact hMsgBit m hb l hl17 z hz)
          rw [evalEmitExpr, hK.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl17, hX] at hE
          simpa [show 64 * l + z = n by omega] using hE
        · simp only [hl17, ↓reduceIte]
          simpa [show 64 * l + z = n by omega] using hPrevEq l hl z hz
      intro n hn
      simp only [Nat.add_sub_cancel]
      have hOutW := (hInOutB (n / 64) (by omega) (n % 64) (Nat.mod_lt _ (by decide))).2
      rw [show 64 * (n / 64) + n % 64 = n by omega] at hOutW
      rw [hOutW, hPermEq n hn]
      have hStepP : spongeAt (m + 1) = Dsig.Emit.keccakP12 (xorBlockKs (spongeAt m) (blockByte m)) := by
        simp [spongeAt, List.range_succ, List.foldl_append]
      rw [hStepP, ksBit_keccakP12 _ n hn]
      have hP12Cong : ∀ (rcs : List UInt64) (f g : Nat → Bool), (∀ j < 1600, f j = g j) →
          ∀ j < 1600, rcs.foldl (fun acc rc => roundB acc rc) f j = rcs.foldl (fun acc rc => roundB acc rc) g j := by
        intro rcs
        induction rcs with
        | nil => intro f g hfg j hj; exact hfg j hj
        | cons rc rest ihR =>
          intro f g hfg j hj
          exact ihR _ _ (fun m hm => roundB_congr hfg rc m hm) j hj
      unfold keccakP12Bits
      rw [hP12Cong zkRc12 _ _ hInMatch n hn]
  -- 5. Final block `commit_0..3`: every bit of `out_0..3` equals `commit`, hence `zkSegmentCommit = commit`!
  have hNumPos : 1 ≤ zkSegNumBlocks sp.len := Nat.succ_le_succ (Nat.zero_le _)
  have hFinSponge : spongeAt (zkSegNumBlocks sp.len) = blockSpongeFinal msg zkCallTreeDomain := by
    have hLenEq : zkSegNumBlocks sp.len = msg.length / 136 + 1 := by
      unfold zkSegNumBlocks zkSegRate; rw [hMsgLen]
    unfold spongeAt blockSpongeFinal
    rw [hLenEq]
  have hFinOut := hBlockInd (zkSegNumBlocks sp.len) hNumPos (Nat.le_refl _)
  rw [hFinSponge] at hFinOut
  have hLastRow : ∀ z < 64, 64 * (sp.blk0 + (zkSegNumBlocks sp.len - 1)) + z =
      64 * (sp.blk0 + zkSegNumBlocks sp.len - 1) + z := by intro z _; omega
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 32
  · have hLenL : (zkSegmentCommit spanBytes salt).length = 32 := by
      unfold zkSegmentCommit zkSegCommitBytes; rw [List.length_map, turboShake256List_32_length]
    rw [List.getElem?_eq_getElem (hLenL.symm ▸ hi), List.getElem?_eq_getElem (hLay.commit_len.symm ▸ hi),
      Option.some.injEq]
    have hLhsLt : (zkSegmentCommit spanBytes salt)[i]'(hLenL.symm ▸ hi) < 256 := by
      unfold zkSegmentCommit; simp only [List.getElem_map]; exact UInt8.toNat_lt _
    have hRhsLt : commit[i]'(hLay.commit_len.symm ▸ hi) < 256 := hLay.commit_lt _ (List.getElem_mem _)
    apply Nat.eq_of_testBit_eq
    intro bit
    by_cases hbit : bit < 8
    · have hGetL : (zkSegmentCommit spanBytes salt)[i]'(hLenL.symm ▸ hi) =
          ((turboShake256List msg zkCallTreeDomain 32).getD i 0).toNat := by
        unfold zkSegmentCommit zkSegCommitBytes
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [turboShake256List_32_length]; exact hi)]
        simp only [List.getElem_map, Option.getD_some]
        rfl
      have hGetR : commit[i]'(hLay.commit_len.symm ▸ hi) = commit.getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hLay.commit_len.symm ▸ hi)]; rfl
      rw [hGetL, hGetR, turboShake256List_32_bit msg zkCallTreeDomain i hi bit hbit]
      let k := i / 8
      let z := 8 * (i % 8) + bit
      have hk4 : k < 4 := by omega
      have hz64 : z < 64 := by omega
      have hOutBit := hFinOut (64 * k + z) (by omega)
      rw [show (64 * k + z) / 64 = k by omega, show (64 * k + z) % 64 = z by omega,
        hLastRow z hz64, show 64 * k + z = 64 * (i / 8) + 8 * (i % 8) + bit by omega] at hOutBit
      -- Apply `commit_{k}` gate at row `lastRow`!
      let lastRow := 64 * (sp.blk0 + zkSegNumBlocks sp.len - 1) + z
      have hLastLt : lastRow < zkKblkRows := by
        have := hLay.in_perm; unfold zkKblkRows zkKblkLogRows zkSegMaxPerms at *; omega
      have hE := eval_gate_at hKblk (hGates _ (mem_zkCommitGates_commit byteTable byteCol hk4)) hLastLt
      have hK := eval_kblk_col (d := d) pub w lastRow
      simp only [evalEmitExpr, evalEmitMul, LawfulCommRing.mul_one, hK.2.2.2.2.2.1,
        hK.2.2.2.2.2.2.2.2.2.1 k hk4, hK.2.2.2.2.2.2.2.2.2.2.2.2.2 k (by omega)] at hE
      rw [hLay.last_blk_on z hz64, hLay.h_on k hk4 z hz64, fp61_one_mul] at hE
      have hEq := LawfulCommRing.eq_of_sub_eq_zero hE
      rw [hOutBit] at hEq
      have hIdxI : 8 * k + z / 8 = i := by omega
      have hModB : z % 8 = bit := by omega
      rw [hIdxI, hModB] at hEq
      exact fpOfBool_inj hEq
    · have hPow8 : 2 ^ 8 ≤ 2 ^ bit := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show _ < 2 ^ 8 from hLhsLt) hPow8),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show _ < 2 ^ 8 from hRhsLt) hPow8)]
  · have hLenL : (zkSegmentCommit spanBytes salt).length = 32 := by
      unfold zkSegmentCommit zkSegCommitBytes; rw [List.length_map, turboShake256List_32_length]
    rw [List.getElem?_eq_none (by rw [hLenL]; omega), List.getElem?_eq_none (by rw [hLay.commit_len]; unfold zkSegCommitBytes; omega)]

/-! ## 1. Hop 1: byte-class JSON `DetVpa` with redaction-bounded escapes & `TurboSHAKE256` binding -/

/-- Byte to character class. `1 {`, `2 }`, `3 [`, `4 ]`, `5 "`, `6 \`, `7` ASCII letter, `8 ,`,
    `9 :`, `10` digit, `11` other printable ASCII, `12` JSON whitespace, `13` anything else (no
    transition consumes it). Class `0` is never produced by a byte: it marks padding rows. -/
def callTreeByteClass (b : Nat) : Nat :=
  if b == 0x7B then 1
  else if b == 0x7D then 2
  else if b == 0x5B then 3
  else if b == 0x5D then 4
  else if b == 0x22 then 5
  else if b == 0x5C then 6
  else if b == 0x2C then 8
  else if b == 0x3A then 9
  else if 0x30 ≤ b && b ≤ 0x39 then 10
  else if (0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A) then 7
  else if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D then 12
  else if 0x21 ≤ b && b ≤ 0x7E then 11
  else 13

/-- Classes that may appear in a string body without changing state. -/
def zkStringBodyClasses : List Nat := [1, 2, 3, 4, 7, 8, 9, 10, 11, 12]

/-- Classes that may follow a backslash (`\"`, `\\`, `\n`/`\u`/..., `\/`). -/
def zkEscapeClasses : List Nat := [5, 6, 7, 11]

/-- States: `0` outside strings, `1` string body, `2` escape opened in clear text, `3` escape
    opened inside a redacted span. Clear transitions never read or enter `3`; redacted
    transitions only read `1` or `3`, never close a string and never touch the stack. -/
def callTreeJsonVpaSpec : DetVpaConfinementSpec where
  initState := 0
  acceptState := 0
  padTrans := ⟨0, 0, 0, 0, 0, 0, 0⟩
  transitions :=
    [⟨0, 1, 0, 0, 1, 0, 1⟩, ⟨0, 3, 0, 0, 1, 0, 2⟩, ⟨0, 2, 0, 0, 0, 1, 1⟩, ⟨0, 4, 0, 0, 0, 1, 2⟩,
     ⟨0, 5, 0, 1, 0, 0, 0⟩] ++
    ([0, 7, 8, 9, 10, 11, 12].map fun c => ⟨0, c, 0, 0, 0, 0, 0⟩) ++
    (zkStringBodyClasses.map fun c => ⟨1, c, 0, 1, 0, 0, 0⟩) ++
    [⟨1, 6, 0, 2, 0, 0, 0⟩, ⟨1, 5, 0, 0, 0, 0, 0⟩] ++
    (zkEscapeClasses.map fun c => ⟨2, c, 0, 1, 0, 0, 0⟩) ++
    (zkStringBodyClasses.map fun c => ⟨1, c, 1, 1, 0, 0, 0⟩) ++
    [⟨1, 6, 1, 3, 0, 0, 0⟩] ++
    (zkEscapeClasses.map fun c => ⟨3, c, 1, 1, 0, 0, 0⟩)

theorem callTreeJsonVpaSpec_length : callTreeJsonVpaSpec.transitions.length = 43 := by decide

theorem callTreeJsonVpaSpec_wf : callTreeJsonVpaSpec.WF := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro t ht
  have hCheck : callTreeJsonVpaSpec.transitions.all (fun tr =>
      decide (tr.st < p61 ∧ tr.ch < p61 ∧ (tr.red = 0 ∨ tr.red = 1) ∧ tr.nxt < p61 ∧
        (tr.call = 0 ∨ tr.call = 1) ∧ (tr.ret = 0 ∨ tr.ret = 1) ∧
        tr.call + tr.ret ≤ 1 ∧ tr.ssym < p61)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hCheck t ht)

/-- Base `DetVpa` descriptor (without the `TurboSHAKE256` commitment extension). -/
def callTreeJsonBaseDescriptor : CanonicalDescriptor :=
  compileDetVpaDescriptor callTreeJsonVpaSpec 8 6 8

/-- Preprocessed `(byte, callTreeByteClass byte)` lookup table for redacted bytes. -/
def callTreeJsonByteClassTable : EmitTable :=
  { name := "bclass"
    logRows := 8
    columns := [
      .preprocessedIndex "b",
      .preprocessedValues "cls" ((List.range 256).map callTreeByteClass),
      .committed "m"
    ] }

def callTreeJsonByteClassPull : EmitLogUpPull :=
  { name := "byte_class"
    source := "tok"
    target := "bclass"
    selector := .col "red"
    multiplicity := "m"
    sourceTuple := [.col "byte", .col "ch"]
    targetTuple := [.col "b", .col "cls"] }

private def extendTokTable (t : EmitTable) : EmitTable :=
  if t.name == "tok" then
    { t with columns := t.columns ++ [
        .pubCol "seg_z0", .pubCol "seg_lane",
        .committed "byte"
      ] ++ (List.range 8).map (fun k => .committed s!"b{k}") }
  else t

/-- 256 bytes, 64 transition rows, mate gaps up to 256, 256-row verified byte-class table, and
    in-circuit z-sliced `TurboSHAKE256` (`Keccak-p[1600, 12]`) commitment binding for all redacted spans. -/
def callTreeJsonDescriptor : CanonicalDescriptor :=
  { callTreeJsonBaseDescriptor with
    tables := callTreeJsonBaseDescriptor.tables.map extendTokTable ++
      [callTreeJsonByteClassTable, zkKblkTable, zkKfTable]
    polyGates := callTreeJsonBaseDescriptor.polyGates ++
      (mkBoolGate "red_bool" "tok" "red" :: zkCommitGates "tok" "byte")
    logupPulls := callTreeJsonBaseDescriptor.logupPulls ++ [callTreeJsonByteClassPull]
    linmemBuses := callTreeJsonBaseDescriptor.linmemBuses ++ zkCommitBuses "tok" "red" }

private def zkJsonBaseTokTable : EmitTable :=
  callTreeJsonBaseDescriptor.tables[0]'(by decide)

private def zkJsonTokTable : EmitTable :=
  extendTokTable zkJsonBaseTokTable

private theorem find_json_tok :
    callTreeJsonDescriptor.tables.find? (fun t => t.name == "tok") = some zkJsonTokTable := rfl

private theorem find_base_tok :
    callTreeJsonBaseDescriptor.tables.find? (fun t => t.name == "tok") = some zkJsonBaseTokTable := rfl

private theorem find_json_bclass :
    callTreeJsonDescriptor.tables.find? (fun t => t.name == "bclass") = some callTreeJsonByteClassTable := rfl

private theorem find_json_kblk :
    callTreeJsonDescriptor.tables.find? (fun t => t.name == "kblk") = some zkKblkTable := rfl

private theorem find_json_kf :
    callTreeJsonDescriptor.tables.find? (fun t => t.name == "kf") = some zkKfTable := rfl

private theorem eval_tok_ext_base (pub wit : TableAssignment) (r : Nat) (c : String)
    (hc : c ∈ ["i", "ch", "red", "pub_ch", "st", "nxt", "depth", "call", "ret", "ssym", "mate"]) :
    evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r c =
      evalEmitColAt (d := callTreeJsonBaseDescriptor) pub wit zkJsonBaseTokTable r c := by
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  exact absurd hc List.not_mem_nil

private theorem eval_tok_bit (pub wit : TableAssignment) (r : Nat) (k : Nat) (hk : k < 8) :
    evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r s!"b{k}" = wit "tok" s!"b{k}" r := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, h => omega

/-- Restricting a satisfying witness of `callTreeJsonDescriptor` back to `callTreeJsonBaseDescriptor`. -/
theorem callTreeJson_sat_base (pub wit : TableAssignment)
    (hSat : Sat callTreeJsonDescriptor pub wit) :
    Sat callTreeJsonBaseDescriptor pub wit := by
  have hFindDelta : callTreeJsonDescriptor.tables.find? (fun t => t.name == "delta") =
      callTreeJsonBaseDescriptor.tables.find? (fun t => t.name == "delta") := rfl
  have hFindBnd : callTreeJsonDescriptor.tables.find? (fun t => t.name == "bnd") =
      callTreeJsonBaseDescriptor.tables.find? (fun t => t.name == "bnd") := rfl
  have hFindRange : callTreeJsonDescriptor.tables.find? (fun t => t.name == "range") =
      callTreeJsonBaseDescriptor.tables.find? (fun t => t.name == "range") := rfl
  have hLogEq : zkJsonTokTable.logRows = zkJsonBaseTokTable.logRows := rfl
  have hTermTokEq : ∀ (op : String) (mul : EmitExpr) (tup : List EmitExpr),
      (∀ r, evalEmitExpr (evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r) mul =
            evalEmitExpr (evalEmitColAt (d := callTreeJsonBaseDescriptor) pub wit zkJsonBaseTokTable r) mul) →
      (∀ r, evalEmitTuple (evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r) tup =
            evalEmitTuple (evalEmitColAt (d := callTreeJsonBaseDescriptor) pub wit zkJsonBaseTokTable r) tup) →
      linmemTermCollect callTreeJsonDescriptor pub wit ⟨op, "tok", mul, tup⟩ =
      linmemTermCollect callTreeJsonBaseDescriptor pub wit ⟨op, "tok", mul, tup⟩ := by
    intro op mul tup hMul hTup
    unfold linmemTermCollect
    rw [find_json_tok, find_base_tok]
    dsimp only
    rw [hLogEq]
    have hAllEq :
        ((List.range (1 <<< zkJsonBaseTokTable.logRows)).all fun r =>
          evalEmitExpr (evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r) mul == Fp61.ofNat 0 ||
          evalEmitExpr (evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r) mul == Fp61.ofNat 1) =
        ((List.range (1 <<< zkJsonBaseTokTable.logRows)).all fun r =>
          evalEmitExpr (evalEmitColAt (d := callTreeJsonBaseDescriptor) pub wit zkJsonBaseTokTable r) mul == Fp61.ofNat 0 ||
          evalEmitExpr (evalEmitColAt (d := callTreeJsonBaseDescriptor) pub wit zkJsonBaseTokTable r) mul == Fp61.ofNat 1) := by
      congr 1; funext r; rw [hMul r]
    have hFiltEq :
        ((List.range (1 <<< zkJsonBaseTokTable.logRows)).filter fun r =>
          evalEmitExpr (evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r) mul == Fp61.ofNat 1) =
        ((List.range (1 <<< zkJsonBaseTokTable.logRows)).filter fun r =>
          evalEmitExpr (evalEmitColAt (d := callTreeJsonBaseDescriptor) pub wit zkJsonBaseTokTable r) mul == Fp61.ofNat 1) := by
      congr 1; funext r; rw [hMul r]
    have hMapEq : ∀ rs : List Nat,
        rs.map (fun r => evalEmitTuple (evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r) tup) =
        rs.map (fun r => evalEmitTuple (evalEmitColAt (d := callTreeJsonBaseDescriptor) pub wit zkJsonBaseTokTable r) tup) :=
      fun rs => List.map_congr_left (fun r _ => hTup r)
    rw [hAllEq, hFiltEq, hMapEq]
  have hTermBndEq : ∀ (op : String) (mul : EmitExpr) (tup : List EmitExpr),
      linmemTermCollect callTreeJsonDescriptor pub wit ⟨op, "bnd", mul, tup⟩ =
      linmemTermCollect callTreeJsonBaseDescriptor pub wit ⟨op, "bnd", mul, tup⟩ := by
    intro op mul tup
    unfold linmemTermCollect
    rw [hFindBnd]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    have hg' := hSat.1 g (by simp only [callTreeJsonDescriptor, List.mem_append]; exact Or.inl hg)
    simp only [callTreeJsonBaseDescriptor, compileDetVpaDescriptor, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · unfold polyGateSat at hg' ⊢; rw [find_json_tok] at hg'; rw [find_base_tok]; dsimp only at hg' ⊢
      rw [hLogEq] at hg'
      have hC : ∀ r, evalEmitExpr (evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r)
            (.mul [.sub (.const 1) (.col "red"), .sub (.col "ch") (.col "pub_ch")]) =
          evalEmitExpr (evalEmitColAt (d := callTreeJsonBaseDescriptor) pub wit zkJsonBaseTokTable r)
            (.mul [.sub (.const 1) (.col "red"), .sub (.col "ch") (.col "pub_ch")]) := fun _ => rfl
      simpa only [List.all_eq_true, hC] using hg'
    · unfold polyGateSat mkBoolGate at hg' ⊢; rw [find_json_tok] at hg'; rw [find_base_tok]; dsimp only at hg' ⊢
      rw [hLogEq] at hg'
      have hC : ∀ r, evalEmitExpr (evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r)
            (.mul [.col "call", .sub (.const 1) (.col "call")]) =
          evalEmitExpr (evalEmitColAt (d := callTreeJsonBaseDescriptor) pub wit zkJsonBaseTokTable r)
            (.mul [.col "call", .sub (.const 1) (.col "call")]) := fun _ => rfl
      simpa only [List.all_eq_true, hC] using hg'
    · unfold polyGateSat mkBoolGate at hg' ⊢; rw [find_json_tok] at hg'; rw [find_base_tok]; dsimp only at hg' ⊢
      rw [hLogEq] at hg'
      have hC : ∀ r, evalEmitExpr (evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r)
            (.mul [.col "ret", .sub (.const 1) (.col "ret")]) =
          evalEmitExpr (evalEmitColAt (d := callTreeJsonBaseDescriptor) pub wit zkJsonBaseTokTable r)
            (.mul [.col "ret", .sub (.const 1) (.col "ret")]) := fun _ => rfl
      simpa only [List.all_eq_true, hC] using hg'
  · intro p hp
    have hp' := hSat.2.1 p (by simp only [callTreeJsonDescriptor, List.mem_append]; exact Or.inl hp)
    simp only [callTreeJsonBaseDescriptor, compileDetVpaDescriptor, List.mem_singleton] at hp
    have hSrcEq : pullSourcesEntries callTreeJsonDescriptor pub wit p.sources =
        pullSourcesEntries callTreeJsonBaseDescriptor pub wit p.sources := by
      rw [hp]
      unfold pullSourcesEntries EmitLogUpPull.sources
      simp only [pullSourcesEntriesWith, pullSourceEntries]
      rw [find_json_tok, find_base_tok]
      simp only [Option.map_some]
      congr 2
    have hTgtEq : callTreeJsonDescriptor.tables.find? (fun t => t.name == p.target) =
        callTreeJsonBaseDescriptor.tables.find? (fun t => t.name == p.target) := by
      rw [hp]; exact hFindDelta
    unfold logupPullSat at hp' ⊢
    rw [hSrcEq, hTgtEq] at hp'
    exact hp'
  · intro b hb
    have hb' := hSat.2.2.1 b (by simp only [callTreeJsonDescriptor, List.mem_append]; exact Or.inl hb)
    simp only [callTreeJsonBaseDescriptor, compileDetVpaDescriptor, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · unfold linmemBusSat at hb' ⊢
      simp only [collectLinMemOp] at hb' ⊢
      rw [hTermTokEq "push" (.const 1) [.add [.col "i", .const 1], .col "nxt", .sub (.add [.col "depth", .col "call"]) (.col "ret")] (fun _ => rfl) (fun _ => rfl),
          hTermTokEq "pop" (.const 1) [.col "i", .col "st", .col "depth"] (fun _ => rfl) (fun _ => rfl),
          hTermBndEq, hTermBndEq] at hb'
      exact hb'
    · unfold linmemBusSat at hb' ⊢
      simp only [collectLinMemOp] at hb' ⊢
      rw [hTermTokEq "push" (.col "call") [.col "depth", .col "ssym", .col "i"] (fun _ => rfl) (fun _ => rfl),
          hTermTokEq "pop" (.col "ret") [.sub (.col "depth") (.const 1), .col "ssym", .col "mate"] (fun _ => rfl) (fun _ => rfl)] at hb'
      exact hb'
  · intro b hb
    have hb' := hSat.2.2.2 b hb
    simp only [callTreeJsonBaseDescriptor, compileDetVpaDescriptor, List.mem_singleton] at hb
    subst hb
    unfold beforeBoundSat at hb' ⊢
    rw [find_json_tok, hFindRange] at hb'
    rw [find_base_tok]
    have hBaseRange : callTreeJsonBaseDescriptor.tables.find? (fun t => t.name == "range") =
        some (callTreeJsonBaseDescriptor.tables[3]'(by decide)) := rfl
    rw [hBaseRange] at hb' ⊢
    dsimp only at hb' ⊢
    have hMapEq :
        ((List.range (1 <<< zkJsonTokTable.logRows)).map fun r =>
          (evalEmitExpr (evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r) (.col "ret"),
           [CommRingOps.sub
             (CommRingOps.sub (evalEmitExpr (evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r) (.col "i"))
               (evalEmitExpr (evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r) (.col "mate")))
             (Fp61.ofNat 1)])) =
        ((List.range (1 <<< zkJsonBaseTokTable.logRows)).map fun r =>
          (evalEmitExpr (evalEmitColAt (d := callTreeJsonBaseDescriptor) pub wit zkJsonBaseTokTable r) (.col "ret"),
           [CommRingOps.sub
             (CommRingOps.sub (evalEmitExpr (evalEmitColAt (d := callTreeJsonBaseDescriptor) pub wit zkJsonBaseTokTable r) (.col "i"))
               (evalEmitExpr (evalEmitColAt (d := callTreeJsonBaseDescriptor) pub wit zkJsonBaseTokTable r) (.col "mate")))
             (Fp61.ofNat 1)])) := by
      rw [hLogEq]; exact List.map_congr_left (fun _ _ => rfl)
    rw [hMapEq] at hb'
    exact hb'

theorem callTreeJson_sound (pub wit : TableAssignment)
    (hSat : Sat callTreeJsonDescriptor pub wit) :
    DetVpaRunSpec callTreeJsonVpaSpec 8 pub wit :=
  compileDetVpaDescriptor_sound callTreeJsonVpaSpec callTreeJsonVpaSpec_wf 8 6 8 (by decide) pub wit
    (callTreeJson_sat_base pub wit hSat)

/-- On every redacted row `r`, `byte_class` forces `tok.byte[r] < 256` and
    `tok.ch[r] = callTreeByteClass (tok.byte[r])`. -/
theorem callTreeJson_redacted_byte_class (pub wit : TableAssignment)
    (hSat : Sat callTreeJsonDescriptor pub wit) {r : Nat} (hr : r < 256)
    (hRed : pub "tok" "red" r = Fp61.ofNat 1) :
    (wit "tok" "byte" r).val < 256 ∧
    wit "tok" "ch" r = Fp61.ofNat (callTreeByteClass (wit "tok" "byte" r).val) := by
  have hPull := hSat.2.1 callTreeJsonByteClassPull (by simp [callTreeJsonDescriptor])
  obtain ⟨b, hb, hTup, _⟩ := logupPullSat_sound_row
    (d := callTreeJsonDescriptor) (p := callTreeJsonByteClassPull)
    (src := zkJsonTokTable) (tgt := callTreeJsonByteClassTable)
    find_json_tok find_json_bclass (by decide) hPull r hr hRed
  have hb256 : b < 256 := hb
  simp only [callTreeJsonByteClassPull, evalEmitTuple, List.map, evalEmitExpr,
    List.cons.injEq, and_true] at hTup
  have hB : evalEmitColAt (d := callTreeJsonDescriptor) pub wit callTreeJsonByteClassTable b "b" =
      Fp61.ofNat b := rfl
  have hCls : evalEmitColAt (d := callTreeJsonDescriptor) pub wit callTreeJsonByteClassTable b "cls" =
      Fp61.ofNat (callTreeByteClass b) := by
    show Fp61.ofNat ((((List.range 256).map callTreeByteClass)[b]?).getD 0) = _
    rw [List.getElem?_map, List.getElem?_range hb256, Option.map_some, Option.getD_some]
  have hByte : evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r "byte" =
      wit "tok" "byte" r := rfl
  have hCh : evalEmitColAt (d := callTreeJsonDescriptor) pub wit zkJsonTokTable r "ch" =
      wit "tok" "ch" r := rfl
  rw [hB, hCls, hByte, hCh] at hTup
  have hVal : (wit "tok" "byte" r).val = b := by
    have hv := congrArg Fp61.val hTup.1.symm
    have hblt : b < p61 := by unfold p61; omega
    simpa [Fp61.ofNat, Nat.mod_eq_of_lt hblt] using hv
  exact ⟨hVal ▸ hb256, hTup.2.symm.trans (by rw [hVal])⟩

/-- **In-circuit `TurboSHAKE256` commitment binding for Hop 1 (`calltree_json`)**: for every
    redacted span `sp` with public 32-byte commitment `commit`, the committed raw bytes in
    `tok.byte` are valid bytes `< 256`, match `callTreeByteClass` in `tok.ch`, and hash via
    RFC 9861 `TurboSHAKE256(salt ‖ spanBytes, 0x2A)[0..32]` to `commit` under the 32-byte
    blinding salt committed in `kblk` block `sp.blk0`. -/
theorem callTreeJson_commit_sound (pub wit : TableAssignment)
    (hSat : Sat callTreeJsonDescriptor pub wit)
    {sp : SegSpanSpec} {commit : List Nat}
    (hLay : ValidSegLayout "tok" "red" 256 pub sp commit) :
    let spanBytes := (List.range sp.len).map fun o => (wit "tok" "byte" (sp.start + o)).val
    (∀ o < sp.len,
      (wit "tok" "byte" (sp.start + o)).val < 256 ∧
      wit "tok" "ch" (sp.start + o) = Fp61.ofNat (callTreeByteClass (wit "tok" "byte" (sp.start + o)).val)) ∧
    zkSegmentCommit spanBytes (extractKblkSalt wit sp.blk0) = commit := by
  have hEach : ∀ r, sp.start ≤ r → r < sp.start + sp.len →
      (wit "tok" "byte" r).val < 256 ∧
      wit "tok" "ch" r = Fp61.ofNat (callTreeByteClass (wit "tok" "byte" r).val) :=
    fun r hr1 hr2 =>
      callTreeJson_redacted_byte_class pub wit hSat (by have := hLay.in_rows; omega) (hLay.live_on r hr1 hr2)
  refine ⟨fun o ho => hEach (sp.start + o) (by omega) (by omega), ?_⟩
  exact zkSegmentBinding_sound (d := callTreeJsonDescriptor) (pub := pub) (w := wit)
    (bt := zkJsonTokTable) (byteTable := "tok") (liveCol := "red") (byteCol := "byte")
    find_json_tok find_json_kblk find_json_kf
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (eval_tok_bit pub wit)
    (fun g hg => hSat.1 g (by simp only [callTreeJsonDescriptor, List.mem_append]; exact Or.inr (List.mem_cons_of_mem _ hg)))
    (fun b hb => hSat.2.2.1 b (by simp only [callTreeJsonDescriptor, List.mem_append]; exact Or.inr hb))
    hLay

theorem zk_spec_redacted :
    ∀ t ∈ callTreeJsonVpaSpec.transitions, t.red = 1 →
      (t.st = 1 ∨ t.st = 3) ∧ (t.nxt = 1 ∨ t.nxt = 3) ∧ t.call = 0 ∧ t.ret = 0 := by
  decide

theorem zk_spec_clear :
    ∀ t ∈ callTreeJsonVpaSpec.transitions, t.red = 0 → t.st ≠ 3 ∧ t.nxt ≠ 3 := by
  decide

theorem zk_spec_clear_det :
    ∀ t₁ ∈ callTreeJsonVpaSpec.transitions, ∀ t₂ ∈ callTreeJsonVpaSpec.transitions,
      t₁.red = 0 → t₂.red = 0 → t₁.st = t₂.st → t₁.ch = t₂.ch → t₁ = t₂ := by
  decide

theorem zk_spec_small : ∀ t ∈ callTreeJsonVpaSpec.transitions,
    t.st < 4 ∧ t.ch < 14 ∧ t.red < 2 ∧ t.nxt < 4 ∧ t.call < 2 ∧ t.ret < 2 ∧ t.ssym < 3 := by
  decide

private theorem ofNat_eq_small {a b : Nat} (ha : a < 16) (hb : b < 16)
    (h : Fp61.ofNat a = Fp61.ofNat b) : a = b :=
  fp61_ofNat_inj_lt (by unfold p61; omega) (by unfold p61; omega) h

private theorem zk_row (pub wit : TableAssignment) (hSat : Sat callTreeJsonDescriptor pub wit)
    (r : Nat) (hr : r < 1 <<< 8) :
    ∃ t ∈ callTreeJsonVpaSpec.transitions,
      wit "tok" "st" r = Fp61.ofNat t.st ∧ wit "tok" "ch" r = Fp61.ofNat t.ch ∧
      pub "tok" "red" r = Fp61.ofNat t.red ∧ wit "tok" "nxt" r = Fp61.ofNat t.nxt ∧
      wit "tok" "call" r = Fp61.ofNat t.call ∧ wit "tok" "ret" r = Fp61.ofNat t.ret :=
  let ⟨_, hDelta, _⟩ := callTreeJson_sound pub wit hSat
  let ⟨t, ht, hSt, hCh, hRed, hNxt, hCall, hRet, _⟩ := hDelta r hr
  ⟨t, ht, hSt, hCh, hRed, hNxt, hCall, hRet⟩

theorem callTreeJson_redacted_interior (pub wit : TableAssignment)
    (hSat : Sat callTreeJsonDescriptor pub wit) (r : Nat) (hr : r < 1 <<< 8)
    (hRed : pub "tok" "red" r = Fp61.ofNat 1) :
    (wit "tok" "st" r = Fp61.ofNat 1 ∨ wit "tok" "st" r = Fp61.ofNat 3) ∧
    (wit "tok" "nxt" r = Fp61.ofNat 1 ∨ wit "tok" "nxt" r = Fp61.ofNat 3) ∧
    wit "tok" "call" r = Fp61.ofNat 0 ∧ wit "tok" "ret" r = Fp61.ofNat 0 := by
  obtain ⟨t, ht, hSt, _, hR, hNxt, hCall, hRet⟩ := zk_row pub wit hSat r hr
  have hs := zk_spec_small t ht
  have hRed1 : t.red = 1 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hRed)
  obtain ⟨hS, hN, hC, hT⟩ := zk_spec_redacted t ht hRed1
  refine ⟨?_, ?_, by rw [hCall, hC], by rw [hRet, hT]⟩
  · rcases hS with h | h <;> rw [hSt, h] <;> simp
  · rcases hN with h | h <;> rw [hNxt, h] <;> simp

theorem callTreeJson_redaction_exit (pub wit : TableAssignment)
    (hSat : Sat callTreeJsonDescriptor pub wit) (r : Nat) (hr : r + 1 < 1 <<< 8)
    (hRed : pub "tok" "red" r = Fp61.ofNat 1) (hClear : pub "tok" "red" (r + 1) = Fp61.ofNat 0) :
    wit "tok" "st" (r + 1) = Fp61.ofNat 1 := by
  obtain ⟨_, _, _, _, hStep, _⟩ := callTreeJson_sound pub wit hSat
  obtain ⟨t, ht, _, _, hR, hNxt, _, _⟩ := zk_row pub wit hSat r (by omega)
  obtain ⟨u, hu, hSu, _, hRu, _, _, _⟩ := zk_row pub wit hSat (r + 1) hr
  have hts := zk_spec_small t ht
  have hus := zk_spec_small u hu
  have hT1 : t.red = 1 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hRed)
  have hU0 : u.red = 0 := ofNat_eq_small (by omega) (by omega) (hRu.symm.trans hClear)
  have hLink : t.nxt = u.st :=
    ofNat_eq_small (by omega) (by omega) (hNxt.symm.trans ((hStep r hr).1.symm.trans hSu))
  have hN := (zk_spec_redacted t ht hT1).2.1
  have hU3 := (zk_spec_clear u hu hU0).1
  have hu1 : u.st = 1 := by omega
  rw [hSu, hu1]

theorem callTreeJson_redaction_entry (pub wit : TableAssignment)
    (hSat : Sat callTreeJsonDescriptor pub wit) (r : Nat) (hr : r + 1 < 1 <<< 8)
    (hClear : pub "tok" "red" r = Fp61.ofNat 0) (hRed : pub "tok" "red" (r + 1) = Fp61.ofNat 1) :
    wit "tok" "st" (r + 1) = Fp61.ofNat 1 := by
  obtain ⟨_, _, _, _, hStep, _⟩ := callTreeJson_sound pub wit hSat
  obtain ⟨t, ht, _, _, hR, hNxt, _, _⟩ := zk_row pub wit hSat r (by omega)
  obtain ⟨u, hu, hSu, _, hRu, _, _, _⟩ := zk_row pub wit hSat (r + 1) hr
  have hts := zk_spec_small t ht
  have hus := zk_spec_small u hu
  have hT0 : t.red = 0 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hClear)
  have hU1 : u.red = 1 := ofNat_eq_small (by omega) (by omega) (hRu.symm.trans hRed)
  have hLink : t.nxt = u.st :=
    ofNat_eq_small (by omega) (by omega) (hNxt.symm.trans ((hStep r hr).1.symm.trans hSu))
  have hN3 := (zk_spec_clear t ht hT0).2
  have hS := (zk_spec_redacted u hu hU1).1
  have hu1 : u.st = 1 := by omega
  rw [hSu, hu1]

theorem callTreeJson_clear_deterministic (pub wit : TableAssignment)
    (hSat : Sat callTreeJsonDescriptor pub wit) (r : Nat) (hr : r < 1 <<< 8)
    (hClear : pub "tok" "red" r = Fp61.ofNat 0) :
    ∃ t ∈ callTreeJsonVpaSpec.transitions, t.red = 0 ∧
      wit "tok" "st" r = Fp61.ofNat t.st ∧ pub "tok" "pub_ch" r = Fp61.ofNat t.ch ∧
      wit "tok" "nxt" r = Fp61.ofNat t.nxt ∧
      wit "tok" "call" r = Fp61.ofNat t.call ∧ wit "tok" "ret" r = Fp61.ofNat t.ret ∧
      ∀ u ∈ callTreeJsonVpaSpec.transitions, u.red = 0 → u.st = t.st → u.ch = t.ch → u = t := by
  obtain ⟨hPT, _⟩ := callTreeJson_sound pub wit hSat
  obtain ⟨t, ht, hSt, hCh, hR, hNxt, hCall, hRet⟩ := zk_row pub wit hSat r hr
  have hts := zk_spec_small t ht
  have hT0 : t.red = 0 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hClear)
  refine ⟨t, ht, hT0, hSt, (hPT r hr hClear).symm.trans hCh, hNxt, hCall, hRet, ?_⟩
  intro u hu hu0 hus huc
  exact zk_spec_clear_det u hu t ht hu0 hT0 hus huc

set_option maxRecDepth 200000 in
/-- `theorem` (`falsifier_json_substituted_redacted_span_rejected`):
    1. Entering a redacted span from a clear byte (state `1` via `callTreeJson_redaction_entry`)
       with an unescaped quote (`0x22`, class `5`) has NO satisfying witness under ANY salt or
       commitment (the `byte_class` table forces `ch = 5` and no redacted transition from state `1`
       reads class `5`).
    2. Substituting benign ASCII (`0x61` = `'a'`) under the same 32-byte zero salt cannot satisfy
       `callTreeJsonDescriptor` against the `TurboSHAKE256` commitment of `[0x22]`. -/
theorem falsifier_json_substituted_redacted_span_rejected :
    let zeroSalt : List Nat := List.replicate 32 0
    let quoteCommit := zkSegmentCommit [0x22] zeroSalt
    (∀ pub wit : TableAssignment, ∀ sp : SegSpanSpec,
      ValidSegLayout "tok" "red" 256 pub sp quoteCommit →
      0 < sp.start → sp.len = 1 →
      pub "tok" "red" (sp.start - 1) = Fp61.ofNat 0 →
      wit "tok" "byte" sp.start = Fp61.ofNat 0x22 →
      ¬ Sat callTreeJsonDescriptor pub wit) ∧
    (∀ pub wit : TableAssignment, ∀ sp : SegSpanSpec,
      ValidSegLayout "tok" "red" 256 pub sp quoteCommit →
      sp.len = 1 →
      wit "tok" "byte" sp.start = Fp61.ofNat 0x61 →
      (∀ l < 4, ∀ z < 64, wit "kblk" s!"msg_{l}" (64 * sp.blk0 + z) = Fp61.ofNat 0) →
      ¬ Sat callTreeJsonDescriptor pub wit) := by
  have hCommitNe : zkSegmentCommit [0x61] (List.replicate 32 0) ≠ zkSegmentCommit [0x22] (List.replicate 32 0) := by
    decide
  have hNoSt1Quote : ∀ t ∈ callTreeJsonVpaSpec.transitions, t.st = 1 → t.red = 1 → t.ch ≠ 5 := by decide
  refine ⟨fun pub wit sp hLay hPos hLen hPrevClear hByte hSat => ?_,
          fun pub wit sp hLay hLen hByte hSalt hSat => ?_⟩
  · have hIn : sp.start < 256 := by have := hLay.in_rows; omega
    have hRed := hLay.live_on sp.start (Nat.le_refl _) (by omega)
    have hEntry : wit "tok" "st" sp.start = Fp61.ofNat 1 := by
      have hPrev : (sp.start - 1) + 1 = sp.start := by omega
      have hE := callTreeJson_redaction_entry pub wit hSat (sp.start - 1) (by omega) hPrevClear (hPrev.symm ▸ hRed)
      rwa [hPrev] at hE
    have hBc := (callTreeJson_redacted_byte_class pub wit hSat hIn hRed).2
    rw [hByte] at hBc
    have hCh5 : wit "tok" "ch" sp.start = Fp61.ofNat 5 := hBc
    obtain ⟨t, ht, hSt, hCh, hR, _, _, _⟩ := zk_row pub wit hSat sp.start hIn
    have hs := zk_spec_small t ht
    have hS1 : t.st = 1 := ofNat_eq_small (by omega) (by omega) (hSt.symm.trans hEntry)
    have hR1 : t.red = 1 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hRed)
    have hC5 : t.ch = 5 := ofNat_eq_small (by omega) (by omega) (hCh.symm.trans hCh5)
    exact hNoSt1Quote t ht hS1 hR1 hC5
  · have hBind := (callTreeJson_commit_sound pub wit hSat hLay).2
    have hBytesEq : ((List.range sp.len).map fun o => (wit "tok" "byte" (sp.start + o)).val) = [0x61] := by
      rw [hLen]
      simp only [List.range_one, List.map_singleton, Nat.add_zero, hByte]
      rfl
    have hSaltEq : extractKblkSalt wit sp.blk0 = List.replicate 32 0 := by
      apply List.ext_getElem (by simp [extractKblkSalt, zkSegSaltBytes])
      intro i h1 h2
      simp only [extractKblkSalt, zkSegSaltBytes, List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hl4 : i / 8 < 4 := by simp [List.length_replicate] at h2; omega
      have hFold0 : ∀ (ks : List Nat) (acc : Nat), (∀ k ∈ ks, k < 8) → acc = 0 →
          ks.foldl (fun a k => a + 2 ^ k * (wit "kblk" s!"msg_{i / 8}" (64 * sp.blk0 + 8 * (i % 8) + k)).val) acc = 0 := by
        intro ks acc hks hacc
        induction ks generalizing acc with
        | nil => exact hacc
        | cons k ks' ih =>
          simp only [List.foldl_cons]
          have hk8 := hks k List.mem_cons_self
          have hz64 : 8 * (i % 8) + k < 64 := by omega
          have hW0 := hSalt (i / 8) hl4 (8 * (i % 8) + k) hz64
          rw [show 64 * sp.blk0 + 8 * (i % 8) + k = 64 * sp.blk0 + (8 * (i % 8) + k) by omega, hW0]
          exact ih _ (fun j hj => hks j (List.mem_cons_of_mem _ hj)) (by simp [hacc]; rfl)
      exact hFold0 (List.range 8) 0 (fun k hk => List.mem_range.mp hk) rfl
    rw [hBytesEq, hSaltEq] at hBind
    exact hCommitNe hBind

/-! ## 2. Hop 2: policy manifest schema as a `CborTreeAut` -/

def kV : List UInt8 := [0x76]
def kCap : List UInt8 := [0x63, 0x61, 0x70]
def kKinds : List UInt8 := [0x6B, 0x69, 0x6E, 0x64, 0x73]
def kSameCustomer : List UInt8 :=
  [0x73, 0x61, 0x6D, 0x65, 0x5F, 0x63, 0x75, 0x73, 0x74, 0x6F, 0x6D, 0x65, 0x72]
def kRefund : List UInt8 := [0x72, 0x65, 0x66, 0x75, 0x6E, 0x64]
def kWebhook : List UInt8 := [0x77, 0x65, 0x62, 0x68, 0x6F, 0x6F, 0x6B]

/-- Upper bound (exclusive) on a policy cap, in minor currency units. -/
def zkPolicyCapBound : Nat := 16777216

/-- Leaf classes: `1 "v"`, `2 "cap"`, `3 "kinds"`, `4 "same_customer"`, `5 "refund"`,
    `6 "webhook"`, `7` other text, `8` uint in `[2, 2^24)` or `0`, `9` uint `1`, `10` anything else. -/
def zkPolicyLeafClass : Dcbor.Cbor → Nat
  | .text b =>
    if b == kV then 1
    else if b == kCap then 2
    else if b == kKinds then 3
    else if b == kSameCustomer then 4
    else if b == kRefund then 5
    else if b == kWebhook then 6
    else 7
  | .uint n => if n == 1 then 9 else if n < zkPolicyCapBound then 8 else 10
  | _ => 10

/-- Manifest `{"v": 1, "cap": <uint < 2^24>, "kinds": [<"refund" | "webhook">, distinct, >= 1],
    "same_customer": 1}` in canonical key order. -/
def zkPolicyAut : CborTreeAut where
  numQ := 13
  numH := 5
  numLeafSym := 11
  acc := fun q => q == 12
  leafClass := zkPolicyLeafClass
  leafDelta := fun s => if s < 11 then some s else none
  hstartArr := 0
  hstepArr := fun h q =>
    if q == 5 then (if h == 0 then some 1 else if h == 2 then some 3 else none)
    else if q == 6 then (if h == 0 then some 2 else if h == 1 then some 3 else none)
    else none
  hfinalArr := fun h => if h == 1 || h == 2 || h == 3 then some 11 else none
  hstartMap := 0
  hstepMap := fun h qk qv =>
    if h == 0 && qk == 1 && qv == 9 then some 1
    else if h == 1 && qk == 2 && (qv == 8 || qv == 9) then some 2
    else if h == 2 && qk == 3 && qv == 11 then some 3
    else if h == 3 && qk == 4 && qv == 9 then some 4
    else none
  hfinalMap := fun h => if h == 4 then some 12 else none

theorem zkPolicyLeafClass_lt (v : Dcbor.Cbor) : zkPolicyLeafClass v < 11 := by
  cases v with
  | text b => simp only [zkPolicyLeafClass]; repeat' split <;> try omega
  | uint n => simp only [zkPolicyLeafClass]; repeat' split <;> try omega
  | _ => simp [zkPolicyLeafClass]

private theorem opt_lt_of_all {o : Option Nat} {n : Nat} (h : o.all (· < n) = true) :
    ∀ x, o = some x → x < n := by
  intro x hx
  subst hx
  simpa using h

theorem zkPolicyAut_wf : zkPolicyAut.WF := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, zkPolicyLeafClass_lt, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∀ s < 11, (zkPolicyAut.leafDelta s).all (· < 13) = true := by decide
    exact fun s hs => opt_lt_of_all (h s hs)
  · have h : ∀ h < 5, ∀ q < 13, (zkPolicyAut.hstepArr h q).all (· < 5) = true := by decide
    exact fun hh hhl q hq => opt_lt_of_all (h hh hhl q hq)
  · have h : ∀ h < 5, (zkPolicyAut.hfinalArr h).all (· < 13) = true := by decide
    exact fun hh hhl => opt_lt_of_all (h hh hhl)
  · have h : ∀ h < 5, ∀ qk < 13, ∀ qv < 13, (zkPolicyAut.hstepMap h qk qv).all (· < 5) = true := by
      decide
    exact fun hh hhl qk hqk qv hqv => opt_lt_of_all (h hh hhl qk hqk qv hqv)
  · have h : ∀ h < 5, (zkPolicyAut.hfinalMap h).all (· < 13) = true := by decide
    exact fun hh hhl => opt_lt_of_all (h hh hhl)

theorem zkPolicyAut_bounded : zkPolicyAut.BoundedFp61 :=
  ⟨zkPolicyAut_wf, by decide, by decide, by decide⟩

/-- 32 linearized steps, 32 transition rows. -/
def callTreePolicyDescriptor : CanonicalDescriptor :=
  compileCborTreeAutDescriptor zkPolicyAut 5 5

theorem callTreePolicy_sat_iff (v : Dcbor.Cbor)
    (hFit : (linearizeCborFrom zkPolicyAut 0 v).length ≤ 1 <<< 5) :
    (∃ w : TableAssignment, Sat callTreePolicyDescriptor (cborTreePub zkPolicyAut 5 v) w) ↔
      acceptsCbor zkPolicyAut v = true :=
  compileCborTreeAutDescriptor_sat_iff zkPolicyAut zkPolicyAut_bounded 5 5 (by decide) (by decide) v hFit

/-- The sample manifest of the demo and the KAT: cap `5000`, both kinds. -/
def zkSamplePolicy : Dcbor.Cbor :=
  .map [(.text kV, .uint 1), (.text kCap, .uint 5000),
        (.text kKinds, .array [.text kRefund, .text kWebhook]), (.text kSameCustomer, .uint 1)]

theorem zkSamplePolicy_accepted : acceptsCbor zkPolicyAut zkSamplePolicy = true := by decide
theorem zkSamplePolicy_fits : (linearizeCborFrom zkPolicyAut 0 zkSamplePolicy).length = 19 := by decide

theorem zkPolicy_rejects_huge_cap :
    acceptsCbor zkPolicyAut
      (.map [(.text kV, .uint 1), (.text kCap, .uint zkPolicyCapBound),
             (.text kKinds, .array [.text kRefund]), (.text kSameCustomer, .uint 1)]) = false := by
  decide

theorem zkPolicy_rejects_missing_same_customer :
    acceptsCbor zkPolicyAut
      (.map [(.text kV, .uint 1), (.text kCap, .uint 5000), (.text kKinds, .array [.text kRefund])]) = false := by
  decide

theorem zkPolicy_rejects_repeated_kind :
    acceptsCbor zkPolicyAut
      (.map [(.text kV, .uint 1), (.text kCap, .uint 5000),
             (.text kKinds, .array [.text kRefund, .text kRefund]), (.text kSameCustomer, .uint 1)]) = false := by
  decide

/-! ## 3. Emission list and known-answer vectors -/

/-- The two pinned circuits. Hop 3 instead uses deterministic closed-template synthesis and
byte-for-byte comparison with the signed request. -/
def callTreeDescriptors : List (String × CanonicalDescriptor) := [
  ("calltree_json", callTreeJsonDescriptor),
  ("calltree_policy", callTreePolicyDescriptor)
]

private def optNat : Option Nat → String
  | some n => toString n
  | none => "-"

private def segCommitKatLine (label : String) (bs : List Nat) (salt : List Nat) : String :=
  let h := zkSegmentCommit bs salt
  s!"seg_commit {label} {byteListToHexLower (bs.map UInt8.ofNat)} " ++
  s!"{byteListToHexLower (salt.map UInt8.ofNat)} " ++
  s!"{byteListToHexLower (h.map UInt8.ofNat)}"

def callTreeKatLines : List String :=
  let ops := linearizeCborFrom zkPolicyAut 0 zkSamplePolicy
  let outs := (evalStepOps zkPolicyAut ops []).getD []
  let emailBytes := "jane.doe@example.com".toUTF8.data.toList.map UInt8.toNat
  let boundary103 := (List.range 103).map fun i => 0x30 + (i % 64)
  let boundary104 := (List.range 104).map fun i => 0x30 + (i % 64)
  let long120Bytes := (List.range 120).map fun i => 0x30 + (i % 64)
  let salt1 := (List.range 32).map fun i => (11 + 7 * i) % 256
  let salt2 := (List.range 32).map fun i => (101 + 13 * i) % 256
  let salt3 := (List.range 32).map fun i => (55 + 19 * i) % 256
  let salt4 := (List.range 32).map fun i => (203 + 3 * i) % 256
  ["# Lean-computed known-answer vectors (written by `lake exe dsig-emit`; do not edit)."] ++
  callTreeDescriptors.map (fun (name, d) =>
    let (bytes, pin) := descriptorCborBytesAndPin d
    s!"pin {name} {bytes.size} {pin}") ++
  [segCommitKatLine "email" emailBytes salt1,
   segCommitKatLine "boundary_103" boundary103 salt2,
   segCommitKatLine "boundary_104" boundary104 salt3,
   segCommitKatLine "multi_block_120" long120Bytes salt4] ++
  (List.range 256).map (fun b => s!"byteclass {b} {callTreeByteClass b}") ++
  [s!"policy_cbor {byteListToHexLower (Dcbor.enc zkSamplePolicy)}"] ++
  (ops.zipIdx.map fun (op, i) =>
    s!"policy_op {i} {op.tag} {op.sym} {optNat op.in1} {optNat op.in2} {optNat op.in3} {outs[i]?.getD 0}") ++
  [s!"policy_accepts {if acceptsCbor zkPolicyAut zkSamplePolicy then 1 else 0}"]

end Dsig.CallTree

#assert_std_axioms
  Dsig.CallTree.ksBit_keccakP12
  Dsig.CallTree.turboShake256List_32_bit
  Dsig.CallTree.zkSegmentBinding_sound
  Dsig.CallTree.callTreeJson_sound
  Dsig.CallTree.callTreeJson_redacted_byte_class
  Dsig.CallTree.callTreeJson_commit_sound
  Dsig.CallTree.falsifier_json_substituted_redacted_span_rejected
  Dsig.CallTree.callTreePolicy_sat_iff
