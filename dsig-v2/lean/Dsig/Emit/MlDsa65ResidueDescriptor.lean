import Dsig.Emit.MlDsa.KeccakF
import Dsig.Ir.EvalCheck

/-! # `mldsa65_residue`: ML-DSA-65 verification without the NTT row machine

The descriptor `mlDsa65ResidueDescriptor` proves the same statement as `mlDsa65DescriptorK`
(knowledge of `(c_tilde, z, h)` that Algorithm 8 accepts) but replaces the mod-`q` row machine `m`,
which computes eighteen NTTs, with one eval check (`Dsig.Ir.EvalCheck`): for each row `r < 6` of
`A`, the identity over `ℤ[X]`

    Σ_s A_rs z_s − 2^13 c t1_r − w'_r = q k_r + (X^256 + 1) h_r

where `A_rs` is the coefficient form of the public `A_hat[r][s]` (`NTT^{-1}`, computed by the
verifier), `w'_r` is the prover's `w'_approx` (the canonical value the `h` table decomposes),
`k_r` a range-checked quotient and `h_r` a free one. Every term is far below `p61`, so the
identity in `Fp61[X]` is the one over `ℤ[X]` (`Dsig.Emit.MlDsa.Residue`), and modulo `q` and
`X^256 + 1` it says `w'_r = NTT^{-1}(A_hat ∘ NTT(z) − NTT(c) ∘ NTT(t1_r 2^13))`
(`Dsig.Emit.MlDsa.wApprox_eq_negacyclic`).

## The identity as one polynomial

Row `r` of the identity sits at exponents `resBase r + n` (`n < 511`), with
`resBase r = 44032 + 2304 r`. The blocks are `2304` apart, more than the `511` coefficients a
row needs, so the six identities are the coefficients of one polynomial. `resBase r + j` is the
value of `h`'s preprocessed column `wa` on row `256 r + j` (the row of `w'_approx` in the old row
machine), which lets the `w'` term read `h` as it is.

Terms (all of `residueCheck`; `X^44032` is the `shift` of the product terms):
* `s < 5`: `X^44032 · F_s · Z_s`, with `F_s = Σ_r X^{2304 r} A_rs` (`pa`, weight `w{s}`) and
  `Z_s = Σ_j z_s[j] X^j` (`z`, weight `w{s}`);
* `−2^13 · X^44032 · T · C`, with `T = Σ_r X^{2304 r} t1_r` (`pt`) and `C = Σ_x c[x] X^x` read from
  the last block of `sb` (`pl − mi`, the challenge after SampleInBall's last step);
* `−Σ_t w'(t) X^{wa(t)}` over the live rows of `h`;
* `−q Σ_t k(t) X^{ex(t)}` and `−(1 + X^256) Σ_t hq(t) X^{ex(t)}` over `hr` (`hq` on `j < 255`).

## Tables
* `z` (`2^11` rows, row `256 s + j`): `zs = z_s[j] + (gamma1 − beta − 1)` as 20 bits `zb`, and
  `zs + 393` as 20 bits `zc`, so `0 ≤ zs ≤ 2 (gamma1 − beta − 1)`, i.e. `|z| < gamma1 − beta`.
* `hr` (`2^11` rows, aligned with `h`): `k + 2^31` as 32 bits `kb`, and `hq`.
* `pa` (`2^13` rows, row `256 (5 r + s) + i`): public `a = A_rs[i]`.
* `pt` (`2^11` rows, row `256 r + i`): public `t = t1_r[i]`.
* `h`, `kin`, `kout`, `st`, `sp`, `sb`, `kf`, `kpin`, `kpout`: as in `mlDsa65DescriptorK`, without
  the pulls into `m` (`h_w`, `sb_out_pl`, `sb_out_mi`).
-/
namespace Dsig.Emit.MlDsa

open Dsig.Ir Dsig.Piop

set_option autoImplicit false

/-- Where row `r` of the identity starts: `h`'s `wa` on row `256 r`. -/
def resBase (r : Nat) : Nat := nttAddr (12 + r) 0 0

/-- The shift of the product terms: `resBase 0`. -/
def resShift : Nat := 44032

#guard resShift == resBase 0 && (List.range 6).all fun r => resBase r == resShift + 2304 * r
-- `wa` on a live row of `h` is `resBase (t / 256) + t % 256`.
#guard (List.range hLive).all fun t => nttAddr (12 + t / 256) 0 (t % 256) == resBase (t / 256) + t % 256

/-! ## `z` -/

def zResLog : Nat := 11
def zResLive : Nat := lCols * 256
/-- `gamma1 − beta − 1`, the offset of a stored `z` coefficient. -/
def zOff : Nat := gamma1 - beta - 1
/-- `2^20 − 1 − 2 zOff`: `zs + zTop < 2^20` iff `zs ≤ 2 zOff`. -/
def zTop : Nat := 393

#guard zOff == 524091 && zTop + 2 * zOff == 2 ^ 20 - 1

def zbBits := names "zb" 20
def zcBits := names "zc" 20

def zResTable : EmitTable :=
  { name := "z", logRows := zResLog
    columns := (zbBits ++ zcBits).map .committed ++
      [.preprocessedIndex "i",
       pre 2048 "live" fun t => b2n (t < zResLive),
       pre 2048 "ex" fun t => if t < zResLive then t % 256 else 0] ++
      (List.range lCols).map fun s => pre 2048 s!"w{s}" fun t => b2n (t < zResLive && t / 256 == s) }

def g_z_range : EmitPolyGate :=
  gate "z_range" "z" (.mul [c "live", .sub (.add [packL zbBits, k zTop]) (packL zcBits)])

def zResGates : List EmitPolyGate := boolGatesOf "z" (zbBits ++ zcBits) ++ [g_z_range]

/-! ## `hr` -/

def kResBits := names "kb" 32
/-- `2^31`: `k + kOff` is the 32-bit number `kb` holds. -/
def kOff : Nat := 2 ^ 31

def hrTable : EmitTable :=
  { name := "hr", logRows := hLog
    columns := (kResBits ++ ["hq"]).map .committed ++
      [.preprocessedIndex "i",
       pre 2048 "live" fun t => b2n (t < hLive),
       pre 2048 "hl" fun t => b2n (t < hLive && t % 256 < 255),
       pre 2048 "ex" fun t => if t < hLive then resBase (t / 256) + t % 256 else 0] }

def hrGates : List EmitPolyGate := boolGatesOf "hr" kResBits

/-! ## The public tables -/

def paLive : Nat := kRows * lCols * 256

def paTable : EmitTable :=
  { name := "pa", logRows := 13
    columns := [.pubCol "a", .preprocessedIndex "i",
      pre 8192 "ex" fun t => if t < paLive then 2304 * (t / 256 / lCols) + t % 256 else 0] ++
      (List.range lCols).map fun s => pre 8192 s!"w{s}" fun t => b2n (t < paLive && t / 256 % lCols == s) }

def ptTable : EmitTable :=
  { name := "pt", logRows := 11
    columns := [.pubCol "t", .preprocessedIndex "i",
      pre 2048 "live" fun t => b2n (t < hLive),
      pre 2048 "ex" fun t => if t < hLive then 2304 * (t / 256) + t % 256 else 0] }

/-! ## The residue identity -/

def negP (v : Nat) : Nat := (p61 - v % p61) % p61

def zTerm (s : Nat) : EmitEvalTerm :=
  { coeff := 1, shift := resShift,
    factor := some { table := "pa", weight := s!"w{s}", exponent := "ex", value := c "a" },
    poly := { table := "z", weight := s!"w{s}", exponent := "ex", value := .sub (packL zbBits) (k zOff) } }

def cTerm : EmitEvalTerm :=
  { coeff := negP (2 ^ dBits), shift := resShift,
    factor := some { table := "pt", weight := "live", exponent := "ex", value := c "t" },
    poly := { table := "sb", weight := "lastb", exponent := "xc", value := .sub (c "pl") (c "mi") } }

def wTerm : EmitEvalTerm :=
  { coeff := negP 1, shift := 0, factor := none,
    poly := { table := "h", weight := "live", exponent := "wa", value := packL wbBits } }

def kTerm : EmitEvalTerm :=
  { coeff := negP q, shift := 0, factor := none,
    poly := { table := "hr", weight := "live", exponent := "ex", value := .sub (packL kResBits) (k kOff) } }

def hqTerm (shift : Nat) : EmitEvalTerm :=
  { coeff := negP 1, shift := shift, factor := none,
    poly := { table := "hr", weight := "hl", exponent := "ex", value := c "hq" } }

def residueCheck : EmitEvalCheck :=
  { name := "residue",
    terms := (List.range lCols).map zTerm ++ [cTerm, wTerm, kTerm, hqTerm 0, hqTerm 256] }

/-! ## The descriptor -/

def mlDsa65ResidueDescriptor : CanonicalDescriptor :=
  { tables := [zResTable, hTable, hrTable, kinTable, koutTable, stTable, spTable, sbTable, paTable,
      ptTable, kfTable, kpinTable, kpoutTable]
    polyGates := zResGates ++ hGates ++ hrGates ++ kGates ++ stGates ++ spGates ++ sbGates ++ kfGates
    logupPulls := hPulls.tail ++ kPulls ++ stPulls ++ spPulls ++ sbPulls.take 2
    linmemBuses := kfBuses
    beforeBounds := []
    keccakCalls := []
    evalChecks := [residueCheck] }

#guard hPulls.tail.all (·.target != "m") && (sbPulls.take 2).all (·.target != "m")
#guard (validateDescriptor mlDsa65ResidueDescriptor).isOk
#guard (validateEvalChecks mlDsa65ResidueDescriptor).isOk
-- The degree bound (the Schwartz–Zippel numerator): the `X^256 h` term over `ex`'s largest value
-- (on `j = 255`, a row `hl` zeroes, so the identity's true degree is at most `resBase 5 + 510`).
#guard evalCheckDegree mlDsa65ResidueDescriptor residueCheck == resBase 5 + 255 + 256

end Dsig.Emit.MlDsa
