-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Program
import Dsig.Emit.MlDsa.Spec

/-!
# FIPS 204 ML-DSA-44 verification specification and 16-region SemVM book

Specializes `PanZk.Zkvm.MlDsaBook` to the NIST FIPS 204 ML-DSA-44 parameter set
(`k = 4`, `l = 4`, `gamma1 = 2^17`, `gamma2 = (q - 1) / 88 = 95232`, `tau = 39`,
`beta = 78`, `omega = 80`, `|c_tilde| = 32`, `|pk| = 1312`, `|sig| = 2420`).

Nine of the sixteen regions (`sponge`, `zeta`, `ntt`, `chal`, `unpack`, `field`,
`block`, `reject`, `ball`) are reused verbatim from `PanZk.Zkvm.MlDsaBook` along
with their existing `RegionSatisfiesContract` proofs. The remaining seven regions
(`ntts44`, `range44`, `expand44`, `hint44`, `row44`, `mult44`, `sig44`) specialize
the dimension, `z` norm bound, `UseHint` for `gamma2 = 95232`, 6-bit `w1Encode`,
and context-parametric 1- or 2-block `mu = SHAKE256(tr || M', 64)` absorption.
-/

namespace PanZk.Zkvm.MlDsa44Book

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book (Word DW dwAt readD allocD sameD)
open Dsig.Emit.MlDsa (q dBits Poly tab tab_getD ntt invNtt sumRange zModQ
  shake256 rejNttPoly byteBit readBits SibState)

set_option autoImplicit false

/-! ## FIPS 204 ML-DSA-44 parameters and pure verification specification -/

def tau44 : Nat := 39
def gamma1_44 : Nat := 2 ^ 17
def gamma2_44 : Nat := 95232
def kRows44 : Nat := 4
def lCols44 : Nat := 4
def beta44 : Nat := 78
def omega44 : Nat := 80
def ctildeBytes44 : Nat := 32
def pkBytes44 : Nat := 1312
def sigBytes44 : Nat := 2420

#guard gamma2_44 * 88 == q - 1 && beta44 == tau44 * 2 && pkBytes44 == 32 + kRows44 * 320

/-- Algorithm 36 `Decompose` for ML-DSA-44 (`gamma2 = (q - 1) / 88 = 95232`, `m = 44`). -/
def decompose44 (r : Nat) : Nat × Int :=
  let rp : Int := (r % q : Nat)
  let t : Int := rp % (2 * gamma2_44 : Nat)
  let r0 : Int := if t > (gamma2_44 : Nat) then t - (2 * gamma2_44 : Nat) else t
  if rp - r0 = (q - 1 : Nat) then (0, r0 - 1) else (((rp - r0) / (2 * gamma2_44 : Nat)).toNat, r0)

/-- Algorithm 40 `UseHint` for ML-DSA-44 (`m = 44`, returns value in `0..43`). -/
def useHint44 (h : Bool) (r : Nat) : Nat :=
  let d := decompose44 r
  if h then (if d.2 > 0 then (d.1 + 1) % 44 else (d.1 + 43) % 44) else d.1

#guard decompose44 (q - 1) == (0, -1) && decompose44 0 == (0, 0) && decompose44 gamma2_44 == (0, 95232)
#guard decompose44 (gamma2_44 + 1) == (1, -95231) && useHint44 true (q - 1) == 43
#guard useHint44 true (q - 2) == 43 && useHint44 true (gamma2_44) == 1 && useHint44 false (q - 1) == 0

/-- One step of `SampleInBall` (Algorithm 29) for `tau = 39`. -/
def sibStep44 (signs : Nat → Bool) (st : SibState) (b : Nat) : SibState :=
  if st.i ≤ 255 ∧ b ≤ st.i then
    { i := st.i + 1
      c := tab fun x =>
        if x = b then (if signs (st.i + tau44 - 256) then q - 1 else 1)
        else if x = st.i then st.c.getD b 0 else st.c.getD x 0 }
  else st

/-- Algorithm 29 `SampleInBall` for ML-DSA-44 (`tau = 39`, `blocks` SHAKE256 rate blocks). -/
def sampleInBall44 (blocks : Nat) (ctilde : List UInt8) : Option Poly :=
  let s := shake256 ctilde (136 * blocks)
  let st := (s.drop 8).foldl (fun st b => sibStep44 (byteBit s) st b.toNat) ⟨256 - tau44, tab fun _ => 0⟩
  if st.i = 256 then some st.c else none

/-- Coefficient `j` of row `r` of `A_hat ∘ NTT(z) - NTT(c) ∘ NTT(t1 · 2^d)` for `l = 4`. -/
def wHatCoeff44 (aHat : Nat → Nat → Nat → Nat) (zHat : Nat → Nat → Nat) (cHat tHat : Nat → Nat)
    (r j : Nat) : Nat :=
  (sumRange lCols44 (fun s => aHat r s j * zHat s j) + (q - cHat j * tHat j % q)) % q

/-- Algorithm 8 step 9 for ML-DSA-44 (`l = 4`). -/
def wApprox44 (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (c : Poly)
    (z : Nat → Nat → Int) (r : Nat) : Poly :=
  let cHat := ntt c
  let zHat := (Array.range lCols44).map fun s => ntt (tab fun j => zModQ (z s j))
  let tHat := ntt (tab fun j => t1 r j * 2 ^ dBits % q)
  invNtt <| tab <| wHatCoeff44 aHat (fun s j => (zHat.getD s #[]).getD j 0)
    (fun j => cHat.getD j 0) (fun j => tHat.getD j 0) r

/-- Algorithm 28 `w1Encode` for ML-DSA-44 (`gamma2 = (q-1)/88`, 6 bits/coeff, 192 B/row, 768 B total):
every group of 4 coefficients `(a0, a1, a2, a3)` packs into 3 bytes little-endian:
`b0 = a0 + 64 * (a1 % 4)`, `b1 = a1 / 4 + 16 * (a2 % 16)`, `b2 = a2 / 16 + 4 * a3`. -/
def w1Encode44 (w1 : Nat → Nat → Nat) : List UInt8 :=
  (List.range (kRows44 * 192)).map fun n =>
    let r := n / 192
    let k := n % 192
    let g := k / 3
    let rem := k % 3
    let a0 := w1 r (4 * g)
    let a1 := w1 r (4 * g + 1)
    let a2 := w1 r (4 * g + 2)
    let a3 := w1 r (4 * g + 3)
    if rem == 0 then UInt8.ofNat (a0 % 64 + 64 * (a1 % 4))
    else if rem == 1 then UInt8.ofNat ((a1 % 64) / 4 + 16 * (a2 % 16))
    else UInt8.ofNat ((a2 % 64) / 16 + 4 * (a3 % 64))

/-- `||z||_∞ < gamma1_44 - beta44 = 130994`. -/
def zNormOk44 (z : Nat → Nat → Int) : Bool :=
  (List.range lCols44).all fun s => (List.range 256).all fun j =>
    decide (-((gamma1_44 - beta44 : Nat) : Int) < z s j ∧ z s j < ((gamma1_44 - beta44 : Nat) : Int))

/-- Total hint weight across all `4` rows of ML-DSA-44. -/
def hintWeight44 (h : Nat → Nat → Bool) : Nat :=
  sumRange kRows44 fun r => sumRange 256 fun j => if h r j then 1 else 0

/-- `w1' = UseHint44(h, w'_approx)` for all `4` rows. -/
def w1Of44 (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (c : Poly)
    (z : Nat → Nat → Int) (h : Nat → Nat → Bool) : Array Poly :=
  (Array.range kRows44).map fun r =>
    let w := wApprox44 aHat t1 c z r
    tab fun j => useHint44 (h r j) (w.getD j 0)

/-- Algorithm 32 `ExpandA` for ML-DSA-44 (`4 × 4` matrix). -/
def expandA44 (rho : List UInt8) : Option (Nat → Nat → Nat → Nat) :=
  let polys := (List.range (kRows44 * lCols44)).map fun n => rejNttPoly rho (n / lCols44) (n % lCols44)
  if polys.all Option.isSome then
    let a := (polys.map fun p => p.getD #[]).toArray
    some fun r s j => (a.getD (r * lCols44 + s) #[]).getD j 0
  else none

/-- Public-key `t1` unpacking for ML-DSA-44 (`4` rows × `256` ten-bit coefficients). -/
def pkT1_44 (pk : List UInt8) (r j : Nat) : Nat :=
  readBits pk.toArray (8 * 32 + 10 * (256 * r + j)) 10

/-- Algorithm 8 steps 8..13 on decoded ML-DSA-44 inputs. -/
def verifyDecoded44 (blocks : Nat) (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat)
    (mu : List UInt8) (ctilde : List UInt8) (z : Nat → Nat → Int) (h : Nat → Nat → Bool) : Bool :=
  match sampleInBall44 blocks ctilde with
  | none => false
  | some c =>
    let w1 := w1Of44 aHat t1 c z h
    zNormOk44 z && decide (hintWeight44 h ≤ omega44) &&
      (ctilde.length == ctildeBytes44 &&
        shake256 (mu ++ w1Encode44 fun r j => (w1.getD r #[]).getD j 0) ctildeBytes44 == ctilde)

/-- Decoded ML-DSA-44 signature components `(c_tilde, z, h)`. -/
structure DecSig44 where
  ctilde : List UInt8
  z : Nat → Nat → Int
  h : Nat → Nat → Bool

/-- Decoded FIPS 204 ML-DSA-44 internal verification on raw `pk` (`1312` B) and formatted `M'`. -/
def mldsa44Decoded (pk mPrime : List UInt8) (σ : DecSig44) : Prop :=
  pk.length = pkBytes44 ∧
  ∃ aHat, expandA44 (pk.take 32) = some aHat ∧
    verifyDecoded44 2 aHat (pkT1_44 pk) (shake256 (shake256 pk 64 ++ mPrime) 64) σ.ctilde σ.z σ.h = true

/-- Pure ML-DSA-44 FIPS 204 Algorithm 3 verification (`M' = 0x00 || |ctx| || ctx || msg`). -/
def mldsa44Pure (pk msg ctx : List UInt8) (σ : DecSig44) : Prop :=
  ctx.length ≤ 255 ∧ mldsa44Decoded pk ([0, UInt8.ofNat ctx.length] ++ ctx ++ msg) σ

/-! ## SemVM ML-DSA-44 specialized regions -/

/-- Branchless, multiplication-free `UseHint44(h, w)` for `w < q`, `h < 2`, returned in bits `58..63`.
Uses `t = w + 95231`, `u = t >>> 11`, `q0 = (u * 2818) >>> 18` (`2818 = 2^11 + 2^9 + 2^8 + 2`),
and `q0 * 190464 = q0 * (2^17 + 2^15 + 2^14 + 2^13 + 2^11)`, which guarantees
`0 ≤ t - q0 * 190464 < 2 * 190464` across all `w < 8380417`. -/
def useHint44W (zero one : W .u64) (w h : W .u64) : SemM (W .u64) := do
  let bound ← constW qW
  requireLtW w bound
  let hh ← shrW h 1
  requireEqW hh zero
  let t ← addKW w 95231#64
  let u ← shrW t 11
  -- `u * 2818 = (u <<< 11) + (u <<< 9) + (u <<< 8) + (u <<< 1)`
  let u11 ← shlW u 11
  let u9 ← shlW u 9
  let u8 ← shlW u 8
  let u1 ← shlW u 1
  let p1 ← u11 +w u9
  let p2 ← u8 +w u1
  let p ← p1 +w p2
  let q0 ← shrW p 18
  -- `q0 * 190464 = (q0 <<< 17) + (q0 <<< 15) + (q0 <<< 14) + (q0 <<< 13) + (q0 <<< 11)`
  let q17 ← shlW q0 17
  let q15 ← shlW q0 15
  let q14 ← shlW q0 14
  let q13 ← shlW q0 13
  let q11 ← shlW q0 11
  let m1 ← q17 +w q15
  let m2 ← q14 +w q13
  let m3 ← m1 +w m2
  let prod ← m3 +w q11
  let rem0 ← t -w prod
  let alpha ← constW 190464#64
  let over ← alpha <=w rem0
  let b ← muxW over one zero
  let qDiv ← q0 +w b
  let less ← muxW over alpha zero
  let rem ← rem0 -w less
  let g2 ← constW 95232#64
  let above ← g2 <=w rem
  let c44 ← constW 44#64
  let is44 ← qDiv === c44
  let qMod ← muxW is44 zero qDiv
  let c43 ← constW 43#64
  let is43 ← qMod === c43
  let qPlus ← qMod +w one
  let up ← muxW is43 zero qPlus
  let is0 ← qMod === zero
  let qMinus ← qMod -w one
  let down ← muxW is0 c43 qMinus
  let shifted ← muxW above up down
  let hm ← bit0W h
  let val ← muxW hm shifted qMod
  shlW val 58

/-- `13`: ML-DSA-44 hint & 6-bit `w1` packer.
`arg0` = cell of `w`, `arg1` = remaining cells (out of `128`).
Carried (`10` words): `[hp, g, lo0, lo1, lo2, hi0, hi1, hi2, c, i]`.
Every `32` cells (`32 × 6 = 192` bits = `3` words per half-row), checks the `3` cells
`(lo0', hi0'), (lo1', hi1'), (lo2', hi2')` at `g, g + 1, g + 2` and advances `g` by `3`. -/
def hint44Prog : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let hp ← carryInW 0
  let g ← carryInW 1
  let lo0 ← carryInW 2
  let lo1 ← carryInW 3
  let lo2 ← carryInW 4
  let hi0 ← carryInW 5
  let hi1 ← carryInW 6
  let hi2 ← carryInW 7
  let c ← carryInW 8
  let i ← carryInW 9
  let zero ← constW 0#64
  let one ← constW 1#64
  let w ← consReadW p.toConsPtr
  let h ← consReadW hp.toConsPtr
  let x ← useHint44W zero one w.1 h.1
  let y ← useHint44W zero one w.2 h.2
  let lo0s ← shrW lo0 6
  let lo1u ← shlW lo1 58
  let lo0' ← lo0s ^w lo1u
  let lo1s ← shrW lo1 6
  let lo2u ← shlW lo2 58
  let lo1' ← lo1s ^w lo2u
  let lo2s ← shrW lo2 6
  let lo2' ← lo2s ^w x
  let hi0s ← shrW hi0 6
  let hi1u ← shlW hi1 58
  let hi0' ← hi0s ^w hi1u
  let hi1s ← shrW hi1 6
  let hi2u ← shlW hi2 58
  let hi1' ← hi1s ^w hi2u
  let hi2s ← shrW hi2 6
  let hi2' ← hi2s ^w y
  let c₁ ← c +w h.1
  let c' ← c₁ +w h.2
  let end_ ← constW 31#64
  let wrap ← i === end_
  withGuard wrap (do
    let o0 ← consReadW g.toConsPtr
    requireEqW o0.1 lo0'
    requireEqW o0.2 hi0'
    let g1 ← addKW g 1#64
    let o1 ← consReadW g1.toConsPtr
    requireEqW o1.1 lo1'
    requireEqW o1.2 hi1'
    let g2 ← addKW g 2#64
    let o2 ← consReadW g2.toConsPtr
    requireEqW o2.1 lo2'
    requireEqW o2.2 hi2')
  let three ← constW 3#64
  let up ← muxW wrap three zero
  let g' ← g +w up
  let i₁ ← i +w one
  let i' ← muxW wrap zero i₁
  let p' ← addKW p 1#64
  let hp' ← addKW hp 1#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cHint more p' n' [hp', g', lo0', lo1', lo2', hi0', hi1', hi2', c', i'] c'

/-- `14`: ML-DSA-44 row verifier (`k = 4`, `l = 4`, `wOffset = 4608`, `rowStride = 512`, `12` cells/row of `w1`). -/
def row44Prog : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let t ← carryInW 0
  let h ← carryInW 1
  let g ← carryInW 2
  let w ← carryInW 3
  let a ← carryInW 4
  let z ← carryInW 5
  let c ← carryInW 6
  let zero ← constW 0#64
  let one ← constW 1#64
  let four ← constW 4#64
  let ku ← constW cUnpack
  let _ ← callW ku p t [zero, four]
  let m ← constW 128#64
  let kh ← constW cHint
  let wa ← addKW t 4608#64
  let c' ← callW kh wa m [h, g, zero, zero, zero, zero, zero, zero, c, zero]
  let x ← cellsW g 0 12
  let y ← cellsW w 0 12
  sameL (rowProg.evens x) (y.take 12)
  sameL (rowProg.odds x) (y.drop 12)
  let km ← constW cMult
  let ta ← addKW t 1024#64
  let _ ← callW km a m [z, ta, zero, zero, zero]
  let p' ← addKW p 20#64
  let t' ← addKW t 1152#64
  let h' ← addKW h 128#64
  let g' ← addKW g 12#64
  let w' ← addKW w 12#64
  let a' ← addKW a 512#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cRow more p' n' [t', h', g', w', a', z, c'] c'

/-! ### ML-DSA-44 signature arena layout (in two-word cells from base `b`) -/

/-- `pk` (`1312` B = `82` cells) + SHAKE256 padding (`3` cells) = `10` rate blocks (`85` cells). -/
def aKey44 : Nat := 0
/-- `tr` (`64` B = `4` cells) ++ `M'` ++ SHAKE256 padding, `1` or `2` rate blocks (`17` cells). -/
def aMu44 : Nat := 86
/-- `c_tilde` (`32` B = `2` cells). -/
def aHash44 : Nat := 104
/-- `mu` (`64` B = `4` cells) ++ `w1Encode44` (`768` B = `48` cells) + padding = `7` rate blocks (`60` cells). -/
def aW1_44 : Nat := 108
/-- `w1` by halves of rows (`4 × 12 = 48` cells). -/
def aHalves44 : Nat := 168
/-- `13` polynomials × `9` NTT layers × `128` cells: `z[0..3], c, t1[0..3], w[0..3]` (`14976` cells). -/
def aPoly44 : Nat := 216
/-- `A_hat` (`4 × 4 = 16` polynomials × `128` cells = `2048` cells). -/
def aMatrix44 : Nat := 15192
/-- Sponge outputs: `10` (`pk`) + `2` (`mu`) + `7` (`c_tilde`) + `2` (`ball`) + `96` (`ExpandA`) = `117 × 11 = 1287` cells. -/
def aOut44 : Nat := 17240
/-- Hints (`4 × 128 = 512` cells). -/
def aHints44 : Nat := 18528
/-- Total cells of one ML-DSA-44 signature arena. -/
def sig44Cells : Nat := 19040

/-- `16`: Context-parametric ML-DSA-44 signature verification at `arg0 = b`, root table `arg1 = roots`.
Carried (`1` word): `nMuBlocks ∈ {1, 2}` (number of 136-byte SHAKE256 blocks at `b + aMu44`).
Caller checks the exact formatted `M'` bytes and SHAKE256 padding in `b + aMu44 + 4 ..` and ties
`pk` at `b + aKey44` (`1312` B) to the required key/principal commitment. -/
def sig44ProgFor (strict : Bool) : SemM (W .u64) := do
  let b ← arg0W
  let roots ← arg1W
  let nMu ← carryInW 0
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let yes ← constW 0xFFFFFFFFFFFFFFFF#64
  let pad ← constW 0x1F#64
  let stop ← constW 0x8000000000000000#64
  let ks ← constW cSponge
  let z25 := List.replicate 25 zero
  let ptr := fun k => addKW b (BitVec.ofNat 64 k)
  -- Require `nMu ∈ {1, 2}`.
  let is1 ← nMu === one
  let is2 ← nMu === two
  let muOk ← is1 ||w is2
  requireW muOk
  -- 1. `tr = SHAKE256(pk, 64)` (`1312` B = `82` cells, `10` rate blocks = `170` words = `85` cells).
  let tail ← cellsW b (aKey44 + 82) 3
  sameL tail [pad, zero, zero, zero, zero, stop]
  let o₀ ← ptr aOut44
  let c10 ← constW 10#64
  let _ ← callW ks b c10 (z25 ++ [zero, yes, o₀])
  let tr ← cellsW b (aOut44 + 99) 4
  let trIn ← cellsW b aMu44 4
  sameL trIn tr
  -- 2. `mu = SHAKE256(tr || M', 64)` over `nMu ∈ {1, 2}` rate blocks at `b + aMu44`.
  let muBuf ← ptr aMu44
  let o₁ ← ptr (aOut44 + 110)
  let _ ← callW ks muBuf nMu (z25 ++ [zero, yes, o₁])
  let c110 ← constW (BitVec.ofNat 64 (aOut44 + 110))
  let c121 ← constW (BitVec.ofNat 64 (aOut44 + 121))
  let muOff ← muxW is2 c121 c110
  let muAt ← b +w muOff
  let mu ← cellsW muAt 0 4
  let mu' ← cellsW b aW1_44 4
  sameL mu mu'
  -- 3. `c_tilde = SHAKE256(mu || w1Encode44(w1), 32)` (`832` B = `52` cells, `7` rate blocks).
  let tail' ← cellsW b (aW1_44 + 52) 8
  sameL (tail'.take 15) (pad :: (List.replicate 13 zero ++ [stop]))
  let w ← ptr aW1_44
  let o₂ ← ptr (aOut44 + 132)
  let c7 ← constW 7#64
  let _ ← callW ks w c7 (z25 ++ [zero, yes, o₂])
  let h ← cellsW b (aOut44 + 198) 2
  let ct ← cellsW b aHash44 2
  -- Strict callers require equality here. The comparison region exposes
  -- the computed challenge at b + aOut44 + 198 to the refusal checker.
  (if strict then sameL h ct else pure ())
  -- 4. `c = SampleInBall44(c_tilde)` (`tau = 39`, `from = 217 = 3 * 64 + 25`, `hot = 2^25 = 0x2000000`).
  let o₃ ← ptr (aOut44 + 209)
  let _ ← callW ks zero two (ct ++ [pad] ++ List.replicate 11 zero ++ [stop] ++ List.replicate 8 zero ++ [zero, zero, o₃])
  let s₀ ← cellsW b (aOut44 + 209) 9
  let s₁ ← cellsW b (aOut44 + 220) 9
  let from_ ← constW 217#64
  let bytes ← constW 264#64
  let hot ← constW 0x2000000#64
  let kb ← constW cBall
  let e ← callW kb from_ bytes (s₀.take 1 ++ List.replicate 8 zero ++ [zero, zero, zero, hot] ++ ((s₀.drop 1).take 16 ++ s₁.take 17))
  let e' ← consReadW e.toConsPtr
  let pos ← readD e'.1
  let neg ← readD e'.2
  let c ← ptr (aPoly44 + 4608)
  let m ← constW 128#64
  let kc ← constW cChal
  let _ ← callW kc c m (pos.wires ++ neg.wires)
  -- 5. `A_hat = ExpandA44(rho)` (`16` polys), `13` forward NTTs + `z` range (`4` polys), `4` rows.
  let rho ← cellsW b aKey44 2
  let o₄ ← ptr (aOut44 + 231)
  let a ← ptr aMatrix44
  let c16 ← constW 16#64
  let ke ← constW cExpand
  let _ ← callW ke o₄ a (rho ++ [zero, zero, c16])
  let p ← ptr aPoly44
  let c13 ← constW 13#64
  let kn ← constW cNtts
  let _ ← callW kn p c13 [roots]
  let k ← ptr (aKey44 + 2)
  let t ← ptr (aPoly44 + 5760)
  let hp ← ptr aHints44
  let g ← ptr aHalves44
  let w' ← ptr (aW1_44 + 4)
  let zh ← ptr (aPoly44 + 1024)
  let four ← constW 4#64
  let kr ← constW cRow
  let n ← callW kr k four [t, hp, g, w', a, zh, zero]
  let most ← constW 81#64
  requireLtW n most
  pure zero

/-- Every existing signature consumer still requires a valid signature. -/
def sig44Prog : SemM (W .u64) := sig44ProgFor true

def ntts44Src : SemSrc := SemM.regionC 4 "mldsa44_ntts" 1 1 (nttsProg (nonZ := 9#64))
def range44Src : SemSrc := SemM.regionC 5 "mldsa44_range" 1 0 (rangeProg (minZ := 8249424#64) (spanZ := 261987#64))
def expand44Src : SemSrc := SemM.regionC 9 "mldsa44_expand" 1 7 (expandProg (ell := 4#64))
def hint44Src : SemSrc := SemM.regionC 13 "mldsa44_hint" 1 10 hint44Prog
def row44Src : SemSrc := SemM.regionC 14 "mldsa44_row" 1 7 row44Prog
def mult44Src : SemSrc := SemM.regionC 15 "mldsa44_mult" 1 5 (multProg (ell := 4#64) (wOffset := 4608#64))
def sig44SrcFor (strict : Bool) : SemSrc :=
  SemM.regionC 16 (if strict then "mldsa44_sig" else "mldsa44_challenge") 1 1 (sig44ProgFor strict)

def sig44Src : SemSrc := sig44SrcFor true

/-- All 16 regions (`1..16`) of a book that verifies FIPS 204 ML-DSA-44 signatures:
9 reused verbatim from `PanZk.Zkvm.MlDsaBook`, 7 specialized to ML-DSA-44. -/
def mldsa44Srcs : List SemSrc :=
  [spongeSrc, zetaSrc, nttSrc, ntts44Src, range44Src, chalSrc, unpackSrc, fieldSrc,
   expand44Src, blockSrc, rejectSrc, ballSrc, hint44Src, row44Src, mult44Src, sig44Src]

end PanZk.Zkvm.MlDsa44Book
