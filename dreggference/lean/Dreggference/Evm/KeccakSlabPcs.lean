-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.KeccakSlabKernels

/-!
# `Dreggference.Evm.KeccakSlabPcs` — the commitment phases of the EVM `SolanaKeccakSlab` verifier

Straight-line port of the `dsig-solana-wire/src/slab.rs` crank steps `STEP_RING_SWITCH`,
`STEP_BF_SUMCHECK`, `STEP_BF_WFINAL` (with the proof of work and the query draw),
`STEP_TREE0_LEAVES`, `STEP_TREE0_MERKLE`, `STEP_INNER_TREES` and `STEP_FINAL_CHECK` for the
`Ext3` / 32-byte Keccak-256 / 16-byte salt layout (`TierE80`: tiers `Everyday80` (1),
`EvmUnique80` (3), `EvmJohnson128` (4), `EvmJohnson106` (5)).

Entry point `pcsVerify(uint256[43] state, bytes proof) returns (bool)`: words `0 .. 39` of `state`
are the hand-off block `mHO` of the constraint phases (polynomial basis), words `40, 41, 42` the
transcript state, the squeeze counter and the proof cursor after `STEP_INNER_FINAL`. The BaseFold
parameters are `BaseFoldParams::for_tier(tier, word_vars)` (`hoTier`, `hoWv`); the hand-off
parameter words must agree with them.

## Field arithmetic

Everything is computed in the polynomial basis of `KeccakSlabField`. Two kernels join `fExtMul`:
`Ext3 × GF(2^64)` (two class-split slot products, no `Y` fold) and squaring (bit spreading,
then the `X` fold). The tower constants the Rust multiplies by (`X_0 .. X_5`, the coset basis
`GF2_64::new(1 << i)`, `Y^limb`) enter through `phi`, evaluated in Lean.

* **Ring switch.** `LHS = Σ_u β_u φ_α(s_u) = Σ_i α^i P_i^(2^i)` with
  `P_i = Σ_u β_u^(2^-i) s_u` (`β_u = Π_k X_k^(u_k)`; conjugation is a field automorphism, so
  `(β^(2^-i) s)^(2^i) = β s^(2^i)`). `X_k` lies in `T_(k+1)`, so `X_k^(2^-i)` depends on
  `i mod 2^(k+1)`: the six tensor layers share their products (352 `Ext3 × GF(2^64)` products in
  all: `X_0^(2^-1) = X_0 + 1`). The outer sum is a Horner scheme over squarings, `H_j = P_j + α^(2^-j) H_(j+1)^2`.
* **`W_rs(r_fold, u)`.** The two cranked passes of `ring_switch_w_final_paired_chunk` (sum-check
  pass on `z`, `z^(2^32)`; `W_final` pass on `z^(2^16)`, `z^(2^48)`, recombined with `α^16`,
  `α^32`, `α^48`) are the one sum `Σ_(i<64) α^i Π_t (1 + r_t + z_t^(2^i)) eq(z_tail^(2^i), u)`,
  evaluated here in one pass over a single squaring chain.
* **Coset domain.** `store_disjoint_dom_in_scratch` starts from `basis[i] = e_i`; the basis rows and
  `g0^-1` do not depend on `d0` (a prefix of the same sequence), so they are one Lean table;
  the shifts (which start at `e_d0`) are computed on-chain. A step's twiddles are read from
  nibble tables built when the step is first used.
* **Hashes.** Leaves and nodes hash the proof's own bytes. The folded values that inner-tree
  leaves hash are converted back to tower bytes with the inverse of `phi` (`X^i ↦ alpha^i`).
-/

namespace Dreggference.Evm.KeccakSlab.Pcs

set_option autoImplicit false

open Dreggference.Evm EvmDsl

/-! ## 1. Pure models -/

/-- `a^e` in the polynomial basis (`e < 2^64`). -/
def pexp (a e : Nat) : Nat :=
  (List.range 64).reverse.foldl (fun acc i => let s := pmul acc acc; if e.testBit i then pmul s a else s) 1

/-- `a^e` in the tower (`e < 2^64`). -/
def texp (a e : Nat) : Nat :=
  (List.range 64).reverse.foldl (fun acc i => let s := tmul64 acc acc; if e.testBit i then tmul64 s a else s) 1

def pinv (a : Nat) : Nat := pexp a (2 ^ 64 - 2)
def tinv (a : Nat) : Nat := texp a (2 ^ 64 - 2)

/-- `alpha^i` for `i < 64` (the columns of `phi^-1`). -/
def alphaPows : List Nat := (List.range 64).map alphaPow

/-- `phi^-1 : P → T_6` (`X^i ↦ alpha^i`). -/
def phiInv (y : Nat) : Nat :=
  (List.range 64).foldl (fun acc i => if y.testBit i then acc ^^^ alphaPows.getD i 0 else acc) 0

def phiInv3 (w : Nat) : Nat := pack3 (phiInv (limb w 0)) (phiInv (limb w 1)) (phiInv (limb w 2))

/-- `u64::swap_bytes`. -/
def bswap64 (x : Nat) : Nat := bytesToNatBE (natToBytesBE 8 x).reverse

/-- Rows `(g0^-1, [w_i])` of `store_disjoint_dom_in_scratch` for `steps` steps from basis `b`
(`w_i = b[i + 1] g0^-1`, next basis `w_i^2 + w_i`). -/
def domRows (mul : Nat → Nat → Nat) (inv : Nat → Nat) : Nat → List Nat → List (Nat × List Nat)
  | 0, _ => []
  | k + 1, b =>
    let g := inv (b.headD 0)
    let ws := (b.drop 1).map fun x => mul x g
    (g, ws) :: domRows mul inv k (ws.map fun w => mul w w ^^^ w)

/-- The universal coset rows in the polynomial basis (`d0 ≤ 20`, `16` steps). -/
def domPoly : List (Nat × List Nat) := domRows pmul pinv 16 (phiCols.take 20)
/-- The same rows in the tower, as the Rust computes them. -/
def domTower : List (Nat × List Nat) := domRows tmul64 tinv 16 ((List.range 20).map (2 ^ ·))

/-- Big-endian packing of 64-bit entries into 32-byte words. -/
def pack8 (xs : List Nat) : List Nat :=
  let bs := xs.flatMap (natToBytesBE 8)
  (List.range ((bs.length + 31) / 32)).map fun k =>
    let c := (bs.drop (32 * k)).take 32
    bytesToNatBE (c ++ List.replicate (32 - c.length) 0)

/-- Row-major `w` entries (row `step` has `19 - step` entries) and the `g0^-1` column. -/
def domW : List Nat := (domPoly.map (·.2)).flatten
def domG : List Nat := domPoly.map (·.1)

/-- Packed tables of the tower-to-wire map: word `b` of table half `h` holds, in its 64-bit slot
`q`, `bswap64(phi^-1(b << 8 (4 h + q)))`; column `k` is the entry for `b = 2^k`. -/
def wireCol (h k : Nat) : Nat :=
  (List.range 4).foldl (fun acc q => acc ||| (bswap64 (alphaPows.getD (8 * (4 * h + q) + k) 0) <<< (64 * q))) 0
def wireCols : List Nat := (List.range 8).map (wireCol 0) ++ (List.range 8).map (wireCol 1)

/-- `phi(X_k)` for the tower generators `X_k = e_(2^k)`. -/
def pXk : List Nat := (List.range 6).map fun k => phiCols.getD (2 ^ k) 0

/-- Bit spreading `x ↦ Σ x_i 2^(2i)` on both 128-bit lanes: masks of the shift-`k` step. -/
def spreadMask (k : Nat) : Nat :=
  (List.range 256).foldl (fun acc i => if i % (2 * k) < k then acc ||| (1 <<< i) else acc) 0

def spreadModel (x : Nat) : Nat :=
  [32, 16, 8, 4, 2, 1].foldl (fun v k => (v ||| (v <<< k)) &&& spreadMask k) x

-- `phi^-1` inverts `phi`.
#guard (List.range 64).all fun i => phi (alphaPows.getD i 0) == 2 ^ i
#guard (Kat.gf64A ++ Kat.gf64C).all fun a => phiInv (phi a) == a
-- Spreading then the `X` fold is the polynomial-basis square.
#guard Kat.gf64A.all fun a => red128 (spreadModel a) == pmul a a
#guard Kat.gf64A.all fun a => spreadModel (a ||| (a <<< 128)) == spreadModel a ||| (spreadModel a <<< 128)
-- The coset rows in the polynomial basis are `phi` of the Rust's tower rows.
#guard domTower.map (fun (g, ws) => (phi g, ws.map phi)) == domPoly
#guard domW.length == 184

/-! ## 2. Memory map (all below the `phi` tables' end `0x20000`, so no extra expansion) -/

def mHB : Nat := 0x3500          -- hash frame (0x300 bytes)
def mA : Nat := 0x4000           -- active words: value | index << 224 (200)
def mMI : Nat := 0x5900          -- Merkle indices (200)
def mMH : Nat := 0x7200          -- Merkle hashes (200)
def mPI : Nat := 0x8B00          -- tower-wire tables (2 × 256 words)
def mS : Nat := 0xCB00           -- s_u (64) / nibble tables (2 × 80)
def mNbA : Nat := 0xCB00
def mNbB : Nat := 0xCB00 + 80 * 32
def mL1 : Nat := 0xD300          -- layer buffer (64) / mask monomials
def mL2 : Nat := 0xDB00          -- layer buffer (64) / suffix products
def mK : Nat := 0xE300           -- conjugate constants (64) / coset shifts (16) / table columns
def mSH : Nat := mK
def mRF : Nat := 0xEB00          -- r_fold (16)
def mZ : Nat := 0xED00           -- z chain (16)
def mRoots : Nat := 0xEF00       -- roots (8)
def mFC : Nat := 0xF000          -- final coefficients (8)
def mHyp : Nat := 0xF100         -- xor transform of the final coefficients (8)
def mW : Nat := 0xF200           -- W_rs (4)
def mF : Nat := 0xF280           -- one fiber (4)
def mK0 : Nat := 0xF300          -- phi(X_k) (6)
def mOneR : Nat := 0xF3C0        -- 1 + r_t (16)
def mRho : Nat := 0xF5C0         -- rho (≤ 22)
def mDomW : Nat := 0xF880        -- packed coset rows (184 × 8 B)
def mDomG : Nat := 0xFE40        -- packed g0^-1 (16 × 8 B)

/-! ## 3. Registers (`reg 64 ..`, and four low slots) -/

def rr (i : Nat) : Nat := reg (64 + i)
def rD0 : Nat := rr 0
def rCwv : Nat := rr 1
def rTf : Nat := rr 2
def rFv : Nat := rr 3
def rNt : Nat := rr 4
def rLir : Nat := rr 5
def rQ : Nat := rr 6
def rPow : Nat := rr 7
def rWv : Nat := rr 8
def rNfin : Nat := rr 9
def rAlpha : Nat := rr 10
def rMu : Nat := rr 11
def rGam : Nat := rr 12
def rClm : Nat := rr 13
def rTgt : Nat := rr 14
def rZl : Nat := rr 15
def rCntA : Nat := rr 16
def rI : Nat := rr 17
def rJ : Nat := rr 18
def rK : Nat := rr 19
def rT0 : Nat := rr 20
def rT1 : Nat := rr 21
def rT2 : Nat := rr 22
def rT3 : Nat := rr 23
def rAcc : Nat := rr 24
def rAp : Nat := rr 25
def rProd : Nat := rr 26
def rNb : Nat := rr 27
def rTwJ : Nat := rr 28
def rTw : Nat := rr 29
def rLvl : Nat := rr 30
def rHt : Nat := rr 31
def rMC : Nat := rr 32
def rOut : Nat := rr 33
def rIdx : Nat := rr 34
def rRoot : Nat := rr 35
def rFib : Nat := rr 36
def rApos : Nat := rr 37
def rNext : Nat := rr 38
def rR0 : Nat := rr 39
def rR1 : Nat := rr 40
def rU0 : Nat := rr 41
def rU1 : Nat := rr 42
def rLo : Nat := rr 43
def rHi : Nat := rr 44
def rFtw : Nat := rr 45
def rFr : Nat := rr 46
def rFout : Nat := rr 47
def rStep : Nat := rr 48
def rTree : Nat := rr 49
def rNc : Nat := rr 50
def rDf : Nat := rr 51
def rCode : Nat := rr 52
def rSrcA : Nat := rr 53
def rDstA : Nat := rr 54
def rIn : Nat := rr 55
def rOutB : Nat := rr 56
def rP : Nat := rr 57
def rV : Nat := rr 58
def rM : Nat := rr 59
def rB : Nat := rr 60
def rH : Nat := rr 61
def rStop : Nat := rr 62
def rPm : Nat := rr 63
-- low slots (`0x40 ..`, below every DSL buffer)
def xWo : Nat := 0x40
def xWl : Nat := 0x60
def xLo : Nat := 0x80
def xHi : Nat := 0xa0
def xMid : Nat := 0xc0

/-! ## 4. Statement helpers -/

def pn (n : Nat) : EvmStmt := pushNat n
def at32 (b i : EvmStmt) : EvmStmt := eAdd b (eShl i (pn 5))
def ldD (b i : EvmStmt) : EvmStmt := eMload (at32 b i)
def swD (b i v : EvmStmt) : EvmStmt := mstore (at32 b i) v
def dec (a : Nat) : EvmStmt := sw a (eSub (ld a) (pn 1))
def forR (r : Nat) (n body : EvmStmt) : EvmStmt :=
  seqList [sw r (pn 0), whileDo (eLt (ld r) n) (seqList [body, inc r])]

/-- Write 32-byte words at `addr` (fresh memory: zero words are skipped). -/
def blob (addr : Nat) (ws : List Nat) : EvmStmt :=
  seqList ((ws.zipIdx.filter fun (w, _) => w != 0).map fun (w, i) => sw (addr + 32 * i) (pn w))

/-! ## 5. Field kernels -/

def fnSlot : Nat := kernelCount + 0
def fnSqr : Nat := kernelCount + 1
def fnScal : Nat := kernelCount + 2
def fnToWire : Nat := kernelCount + 3
def fnInitPI : Nat := kernelCount + 4
def fnTw : Nat := kernelCount + 5
def fnBuildNib : Nat := kernelCount + 6
def fnShifts : Nat := kernelCount + 7
def fnFold : Nat := kernelCount + 8
def fnDbg : Nat := kernelCount + 9
def fnClimb : Nat := kernelCount + 10
def fnInsQ : Nat := kernelCount + 11
def fnFold6 : Nat := kernelCount + 12
def fnRing : Nat := kernelCount + 13
def fnSum : Nat := kernelCount + 14
def fnW : Nat := kernelCount + 15
def fnWFin : Nat := kernelCount + 16
def fnPowQ : Nat := kernelCount + 17
def fnTree0 : Nat := kernelCount + 18
def fnInner : Nat := kernelCount + 19
def fnFinal : Nat := kernelCount + 20
def fnPcs : Nat := kernelCount + 21

def sqrTo (dst : Nat) (a : EvmStmt) : EvmStmt := seqList [sw rEA a, .callFn fnSqr, sw dst (ld rER)]
def scalTo (dst : Nat) (a s : EvmStmt) : EvmStmt :=
  seqList [sw rEA a, sw rEB s, .callFn fnScal, sw dst (ld rER)]

/-- `mem[rS3] := slotProduct(mem[rX], mem[rY])`. -/
def fSlot : EvmFn := { name := "_slot_product", body := slotProductCode rS3 }

/-- Spread both 128-bit lanes of the word on top of the stack. -/
def spreadCode : EvmStmt :=
  seqList ([32, 16, 8, 4, 2, 1].flatMap fun k => [dupN 1, pn k, opShl, opOr, pn (spreadMask k), opAnd])

/-- `rER := rEA^2` (`Ext3`, polynomial basis): `[a0^2, a2^2, a1^2 + a2^2]`. -/
def fSqr : EvmFn := {
  name := "_ext_sqr"
  body := seqList [
    slot1 (ld rEA), spreadCode, pn rT, opMstore, red2Body, sw rS1 (ld rT),
    eShr (ld rEA) (pn 128), spreadCode, pn rT, opMstore, red2Body,
    sw rER (xorList [eAnd (ld rS1) (pn m64), eShl (ld rT) (pn 64),
      eShl (eXor (eShr (ld rS1) (pn 128)) (ld rT)) (pn 128)])]
}

/-- `rER := rEA · s` for the `GF(2^64)` scalar `s = rEB mod 2^64` (limb-wise products). -/
def fScal : EvmFn := {
  name := "_ext_scal"
  body := seqList [
    sw rX (slot1 (ld rEA)), sw rY (eAnd (ld rEB) (pn m64)), .callFn fnSlot,
    sw rT (ld rS3), red2Body, sw rS1 (ld rT),
    -- `red2Body` uses `rX`, `rY` as scratch
    sw rX (eShr (ld rEA) (pn 128)), sw rY (eAnd (ld rEB) (pn m64)), .callFn fnSlot,
    sw rT (ld rS3), red2Body,
    sw rER (xorList [eAnd (ld rS1) (pn m64), eShl (eShr (ld rS1) (pn 128)) (pn 64), eShl (ld rT) (pn 128)])]
}

/-- `rW := ext3Word(phi^-1(rW), 0)`: the 24 wire bytes of the tower value of a polynomial-basis
`Ext3`, in the top of the word. -/
def fToWire : EvmFn := {
  name := "_to_wire"
  body := seqList [
    sw xWo (pn 0), sw xWl (pn 0),
    whileDo (eLt (ld xWl) (pn 192)) (seqList (
      [eAnd (eShr (ld rW) (ld xWl)) (pn m64), pn 0] ++
      ((List.range 8).flatMap fun j =>
        let q := j % 4
        let base := if j < 4 then mPI else mPI + 0x2000
        [dupN 2] ++
        (if j = 0 then [pn 5, opShl] else [pn (8 * j - 5), opShr]) ++
        [pn 0x1fe0, opAnd, pn base, opAdd, opMload] ++
        (if q = 0 then [pn m64, opAnd] else if q = 3 then [pn 192, opShr]
         else [pn (64 * q), opShr, pn m64, opAnd]) ++
        [opXor]) ++
      [swapN 1, popS, eSub (pn 192) (ld xWl), opShl, ld xWo, opXor, pn xWo, opMstore,
       sw xWl (eAdd (ld xWl) (pn 64))])),
    sw rW (ld xWo)]
}

/-- Build the two packed tower-wire tables (`T[b + 2^k] = T[b] ^ col_k`). -/
def fInitPI : EvmFn := {
  name := "_init_wire_tables"
  body := seqList [
    blob mK wireCols,
    forR rK (pn 16) (seqList [
      sw rT0 (eAdd (pn mPI) (eShl (eShr (ld rK) (pn 3)) (pn 13))),
      sw rT1 (eShl (pn 1) (eAnd (ld rK) (pn 7))),
      sw rT2 (ldI mK (ld rK)),
      forR rJ (ld rT1) (swD (eAdd (ld rT0) (eShl (ld rT1) (pn 5))) (ld rJ)
        (eXor (ldD (ld rT0) (ld rJ)) (ld rT2)))])]
}

/-- `rTw := twiddle(step, rTwJ)` from the step's nibble tables at `rNb`. -/
def fTw : EvmFn := {
  name := "_twiddle"
  body := sw rTw (xorList ((List.range 5).map fun q =>
    eMload (eAdd (ld rNb) (eAdd (pn (512 * q)) (eShl (eAnd (eShr (ld rTwJ) (pn (4 * q))) (pn 15)) (pn 5))))))
}

/-- Nibble tables of step `rStep` at `rNb`: table `p` maps a nibble `x` to the sum of the row
entries `w_(4p + k)` over the bits `k` of `x` (entries `≥ d0 - step - 1` are zero, as in the
Rust row), table `0` also carries the shift. -/
def fBuildNib : EvmFn := {
  name := "_build_nibbles"
  body := seqList [
    sw rT0 (eAdd (pn mDomW) (eShl (eShr (eMul (ld rStep) (eSub (pn 39) (ld rStep))) (pn 1)) (pn 3))),
    sw rT3 (eSub (eSub (ld rD0) (ld rStep)) (pn 1)),
    forR rB (pn 20) (seqList [
      sw rT1 (eAdd (ld rNb) (eShl (eShr (ld rB) (pn 2)) (pn 9))),
      whenDo (isZ (eAnd (ld rB) (pn 3))) (mstore (ld rT1) (eMul (ldI mSH (ld rStep)) (isZ (ld rB)))),
      sw rT2 (eMul (eShr (eMload (eAdd (ld rT0) (eShl (ld rB) (pn 3)))) (pn 192)) (eLt (ld rB) (ld rT3))),
      sw rH (eShl (pn 1) (eAnd (ld rB) (pn 3))),
      forR rJ (ld rH) (swD (eAdd (ld rT1) (eShl (ld rH) (pn 5))) (ld rJ)
        (eXor (ldD (ld rT1) (ld rJ)) (ld rT2)))])]
}

/-- Coset shifts `SH[step]` for `step < cwv`: `s = shift · g0^-1`, next shift `s^2 + s`,
starting from `phi(e_d0)` (read from the `phi` byte tables). -/
def fShifts : EvmFn := {
  name := "_coset_shifts"
  body := seqList [
    sw rT0 (eMload (eAdd (pn tblPhi) (eAdd (eShl (eShr (ld rD0) (pn 3)) (pn 13))
      (eShl (eShl (pn 1) (eAnd (ld rD0) (pn 7))) (pn 5))))),
    forR rK (ld rCwv) (seqList [
      scalTo rT1 (ld rT0) (eShr (eMload (eAdd (pn mDomG) (eShl (ld rK) (pn 3)))) (pn 192)),
      swI mSH (ld rK) (ld rT1),
      sqrTo rT0 (ld rT1),
      sw rT0 (eXor (ld rT0) (ld rT1))])]
}

/-- `rFout := rLo + (rFr + rFtw) (rLo + rHi)` (`fold_pair`, `rFtw` a `GF(2^64)` twiddle). -/
def fFold : EvmFn := {
  name := "_fold_pair"
  body := seqList [
    emul rFout (eXor (ld rFr) (ld rFtw)) (eXor (ld rLo) (ld rHi)),
    sw rFout (eXor (ld rFout) (ld rLo))]
}

/-- Octopus Merkle climb (`climb_octopus_merkle_in_scratch`): `rMC` leaves `(mMI, mMH)`, height
`rHt`, root `rRoot`; siblings from the proof at the cursor. -/
def fClimb : EvmFn := {
  name := "_merkle_climb"
  body := seqList [
    need (ld rMC) errMerkle,
    sw rLvl (pn 0),
    whileDo (eLt (ld rLvl) (ld rHt)) (seqList [
      sw rOut (pn 0), sw rV (pn 0),
      whileDo (eLt (ld rV) (ld rMC)) (seqList [
        sw rIdx (ldI mMI (ld rV)),
        mstore (pn mHB) (xorList [pn (2 <<< 248), eShl (ld rLvl) (pn 240),
          eShl (le32Word (eShr (ld rIdx) (pn 1))) (pn 208)]),
        ifThenElse (eAnd (eAnd (isZ (eAnd (ld rIdx) (pn 1))) (eLt (eAdd (ld rV) (pn 1)) (ld rMC)))
            (eEq (ldI mMI (eAdd (ld rV) (pn 1))) (eAdd (ld rIdx) (pn 1))))
          (seqList [
            mstore (pn (mHB + 6)) (ldI mMH (ld rV)),
            mstore (pn (mHB + 38)) (ldI mMH (eAdd (ld rV) (pn 1))),
            sw rV (eAdd (ld rV) (pn 2))])
          (seqList [
            need (eLe (eAdd (ld rCUR) (pn 32)) (ld rPLEN)) errMerkle,
            ifThenElse (eAnd (ld rIdx) (pn 1))
              (seqList [mstore (pn (mHB + 6)) (cd (pAt (ld rCUR))), mstore (pn (mHB + 38)) (ldI mMH (ld rV))])
              (seqList [mstore (pn (mHB + 6)) (ldI mMH (ld rV)), mstore (pn (mHB + 38)) (cd (pAt (ld rCUR)))]),
            sw rCUR (eAdd (ld rCUR) (pn 32)),
            inc rV]),
        swI mMI (ld rOut) (eShr (ld rIdx) (pn 1)),
        swI mMH (ld rOut) (eKeccakMem (pn mHB) (pn 70)),
        inc rOut]),
      sw rMC (ld rOut),
      inc rLvl]),
    need (eAnd (eAnd (eEq (ld rMC) (pn 1)) (isZ (ld mMI))) (eEq (ld mMH) (ld rRoot))) errMerkle]
}

/-- Insert `rT0` into the sorted, duplicate-free `mMI[0 .. rCntA]` (binary search, `MCOPY`). -/
def fInsQ : EvmFn := {
  name := "_insert_query"
  body := seqList [
    sw xLo (pn 0), sw xHi (ld rCntA),
    whileDo (eLt (ld xLo) (ld xHi)) (seqList [
      sw xMid (eShr (eAdd (ld xLo) (ld xHi)) (pn 1)),
      ifThenElse (eLt (ldI mMI (ld xMid)) (ld rT0))
        (sw xLo (eAdd (ld xMid) (pn 1))) (sw xHi (ld xMid))]),
    whenDo (isZ (eAnd (eLt (ld xLo) (ld rCntA)) (eEq (ldI mMI (ld xLo)) (ld rT0)))) (seqList [
      mcopy (at32 (pn mMI) (eAdd (ld xLo) (pn 1))) (at32 (pn mMI) (ld xLo))
        (eShl (eSub (ld rCntA) (ld xLo)) (pn 5)),
      swI mMI (ld xLo) (ld rT0),
      inc rCntA])]
}

/-- In-place multilinear fold of the 64-word array at `rIn` (`rM` leading entries, the rest zero)
at the six challenges at `rB` (index bit `k` binds challenge `k`, as in `fill_eq_table`):
`mem[rIn] := Σ_x v[x] eq(r, x)`, each layer `v[i] := v[2i] + r (v[2i] + v[2i + 1])`. -/
def fFold6 : EvmFn := {
  name := "_mle_fold6"
  body := forR rK (pn 6) (seqList [
    whenDo (eLt (ld rM) (pn 64)) (swD (ld rIn) (ld rM) (pn 0)),
    sw rM (eShr (eAdd (ld rM) (pn 1)) (pn 1)),
    sw rT2 (ldD (ld rB) (ld rK)),
    forR rI (ld rM) (seqList [
      sw rT0 (ldD (ld rIn) (eShl (ld rI) (pn 1))),
      emul rT1 (ld rT2) (eXor (ld rT0) (ldD (ld rIn) (eAdd (eShl (ld rI) (pn 1)) (pn 1)))),
      swD (ld rIn) (ld rI) (eXor (ld rT0) (ld rT1))])])
}

/-- Debug exit: the phase registers. -/
def fDbg : EvmFn := {
  name := "_debug"
  body := returnWords [ld rTRS, ld rTRC, ld rCUR, ld rAlpha, ld rMu, ld rTgt, ld rGam, ld rClm,
    ld rCntA, ld mRF, ld mFC, ld mA, ld mMI, ld (mRoots + 32), ld mMH, ld rLvl, ld rMC, ld rV]
}

/-! ## 6. Phases -/

/-- `STEP_RING_SWITCH`. -/
def fRing : EvmFn := {
  name := "_ring_switch"
  body := seqList [
    sw rT3 (ld rCUR), advance 1536,
    forR rI (pn 64) (swI mS (ld rI) (pExt (eAdd (ld rT3) (eMul (ld rI) (pn 24))))),
    -- s_dot = Σ_u s_u eq(rho_j, u): the multilinear fold of s at rho_j
    mcopy (pn mL1) (pn mS) (pn 2048),
    sw rIn (pn mL1), sw rB (pn hoRhoJ), sw rM (pn 64), .callFn fnFold6,
    need (eEq (ld mL1) (ld hoSegVal)) errRingSwitch,
    sw rTag (pn 0x40), sw rSrc (pAt (ld rT3)), sw rLen (pn 1536), .callFn fnTrAbsorbCd,
    .callFn fnTrChalNZ, sw rAlpha (ld rCh), .callFn fnTrChalNZ, sw rMu (ld rCh),
    -- P_i = Σ_u β_u^(2^-i) s_u, six tensor layers
    sw rIn (pn mS), sw rOutB (pn mL1),
    forR rK (pn 6) (seqList [
      sw rP (eShl (pn 2) (ld rK)),
      sw rT0 (ldI mK0 (ld rK)), sw mK (ld rT0),
      sw rV (ld rP),
      whileDo (eGt (ld rV) (pn 1)) (seqList [
        dec rV, sqrTo rT0 (ld rT0), swI mK (ld rV) (ld rT0)]),
      sw rM (eShr (pn 32) (ld rK)),
      forR rV (ld rP) (seqList [
        sw rT2 (eAdd (ld rIn) (eShl (eMul (eAnd (ld rV) (eSub (eShr (ld rP) (pn 1)) (pn 1))) (ld rM)) (pn 6))),
        sw rT1 (eAdd (ld rOutB) (eShl (eMul (ld rV) (ld rM)) (pn 5))),
        sw rB (ldI mK (ld rV)),
        forR rJ (ld rM) (seqList [
          sw rT3 (eMload (eAdd (ld rT2) (eAdd (eShl (ld rJ) (pn 6)) (pn 32)))),
          -- layer 0: X_0^(2^-1) = X_0 + 1, so variant 1 is variant 0 plus s_(2m+1)
          ifThenElse (eEq (eAdd (eShl (ld rK) (pn 1)) (ld rV)) (pn 1))
            (sw rT0 (eXor (ldD (ld rOutB) (ld rJ)) (ld rT3)))
            (seqList [
              scalTo rT0 (ld rT3) (ld rB),
              sw rT0 (eXor (ld rT0) (eMload (eAdd (ld rT2) (eShl (ld rJ) (pn 6)))))]),
          swD (ld rT1) (ld rJ) (ld rT0)])]),
      sw rIn (ld rOutB),
      sw rOutB (eXor (ld rOutB) (pn (mL1 ^^^ mL2)))]),
    -- Σ_i α^i P_i^(2^i): H_j = P_j + α^(2^-j) H_(j+1)^2, α^(2^-62) = α^(2^130)
    sw rT0 (ld rAlpha),
    forR rI (pn 130) (sqrTo rT0 (ld rT0)),
    sw rH (eMload (eAdd (ld rIn) (pn (63 * 32)))),
    sw rJ (pn 63),
    whileDo (ld rJ) (seqList [
      dec rJ,
      sqrTo rT1 (ld rH),
      emul rT1 (ld rT0) (ld rT1),
      sw rH (eXor (ld rT1) (ldD (ld rIn) (ld rJ))),
      sqrTo rT0 (ld rT0)]),
    emul rT1 (ld rMu) (ld hoZkGEval),
    sw rTgt (eXor (ld rH) (ld rT1))]
}

/-- `STEP_BF_SUMCHECK` up to the final coefficients (`W_rs` follows in `fW`). -/
def fSum : EvmFn := {
  name := "_bf_sumcheck"
  body := seqList [
    -- z = rho_w ‖ rho_b ‖ 0 (z_len = cwv - 1 ≥ wv + 1)
    forR rI (ld rWv) (swI mZ (ld rI) (ldI hoRhoW (ld rI))),
    swI mZ (ld rWv) (ld hoRhoB),
    sw rT0 (pExt (ld rCUR)), absorbProofExts 0x50 1,
    .callFn fnTrChalNZ, sw rGam (ld rCh),
    emul rT1 (ld rGam) (ld rT0),
    sw rClm (eXor (ld rTgt) (ld rT1)),
    sw mRoots (cd (pAt (pn 12))),
    need (eEq (ld mRoots) (ld hoRoot0)) errMerkle,
    sw rTree (pn 0), sw rNc (pn 1),
    forR rI (ld rTf) (seqList [
      sw rT0 (pExt (ld rCUR)), sw rT1 (pExt (eAdd (ld rCUR) (pn 24))), absorbProofExts 0x51 2,
      .callFn fnTrChal, swI mRF (ld rI) (ld rCh),
      emul rT2 (ld rCh) (ld rT1),
      emul rT2 (ld rCh) (xorList [ld rClm, ld rT1, ld rT2]),
      sw rClm (eXor (ld rT0) (ld rT2)),
      whenDo (eAnd (eEq (eAdd (ld rI) (pn 1)) (ld rNc)) (eLt (eAdd (ld rTree) (pn 1)) (ld rNt))) (seqList [
        inc rTree,
        swI mRoots (ld rTree) (cd (pAt (ld rCUR))),
        sw rTag (pn 0x52), sw rSrc (pAt (ld rCUR)), sw rLen (pn 32), .callFn fnTrAbsorbCd,
        advance 32,
        sw rNc (eAdd (ld rNc) (pn 2))])]),
    forR rI (ld rNfin) (swI mFC (ld rI) (pExt (eAdd (ld rCUR) (eMul (ld rI) (pn 24))))),
    sw rTag (pn 0x53), sw rSrc (pAt (ld rCUR)), sw rLen (eMul (ld rNfin) (pn 24)), .callFn fnTrAbsorbCd,
    sw rCUR (eAdd (ld rCUR) (ld rLen)),
    need (eLe (ld rCUR) (ld rPLEN)) errProofFormat]
}

/-- `W_rs(r_fold, u) = Σ_(i<64) α^i Π_(t<tf) (1 + r_t + z_t^(2^i)) eq(z_tail^(2^i), u)`. -/
def fW : EvmFn := {
  name := "_w_rs"
  body := seqList [
    forR rI (ld rTf) (swI mOneR (ld rI) (eXor (pn 1) (ldI mRF (ld rI)))),
    sw rAp (pn 1),
    forR rK (pn 64) (seqList [
      sw rProd (eXor (ld mOneR) (ld mZ)),
      sw rJ (pn 1),
      whileDo (eLt (ld rJ) (ld rTf)) (seqList [
        emul rProd (ld rProd) (eXor (ldI mOneR (ld rJ)) (ldI mZ (ld rJ))), inc rJ]),
      emul rProd (ld rProd) (ld rAp),
      emul rT0 (ld rProd) (ldI mZ (ld rTf)),
      ifThenElse (eEq (ld rFv) (pn 2))
        (seqList [
          sw mW (xorList [ld mW, ld rProd, ld rT0]),
          sw (mW + 32) (eXor (ld (mW + 32)) (ld rT0))])
        (seqList [
          sw rT1 (eXor (ld rProd) (ld rT0)),
          sw rT3 (ldI mZ (eAdd (ld rTf) (pn 1))),
          emul rT2 (ld rT1) (ld rT3),
          emul rT3 (ld rT0) (ld rT3),
          sw mW (xorList [ld mW, ld rT1, ld rT2]),
          sw (mW + 32) (xorList [ld (mW + 32), ld rT0, ld rT3]),
          sw (mW + 64) (eXor (ld (mW + 64)) (ld rT2)),
          sw (mW + 96) (eXor (ld (mW + 96)) (ld rT3))]),
      emul rAp (ld rAp) (ld rAlpha),
      forR rJ (ld rZl) (sqrTo rT0 (ldI mZ (ld rJ)) |>.seq (swI mZ (ld rJ) (ld rT0)))])]
}

/-- `STEP_BF_WFINAL` up to the dot check: HVZK mask weight, xor transform, `Σ w_final h`. -/
def fWFin : EvmFn := {
  name := "_bf_wfinal"
  body := seqList [
    -- rho = rho_j ‖ rho_w ‖ rho_b, n = 7 + wv
    mcopy (pn mRho) (pn hoRhoJ) (eShl (eAdd (ld rWv) (pn 6)) (pn 5)),
    swI mRho (eAdd (ld rWv) (pn 6)) (ld hoRhoB),
    sw rM (eAdd (ld rWv) (pn 7)),
    sw rAcc (pn 1), sw rI (ld rM),
    whileDo (ld rI) (seqList [
      dec rI, swI mL2 (ld rI) (ld rAcc), emul rAcc (ld rAcc) (ldI mRho (ld rI))]),
    sw mL1 (ld rAcc),
    sw rT3 (pn 1),
    forR rI (ld rM) (seqList [
      emul rT0 (ld rT3) (ldI mL2 (ld rI)),
      swI mL1 (eAdd (ld rI) (pn 1)) (ld rT0),
      emul rT0 (ldI mRho (ld rI)) (ld rAcc),
      swI mL1 (eAdd (eAdd (ld rI) (pn 1)) (ld rM)) (ld rT0),
      emul rT3 (ld rT3) (ldI mRho (ld rI))]),
    -- multilinear fold of the 2n + 1 monomials over r_fold[0..6]
    sw rIn (pn mL1), sw rB (pn mRF), sw rM (eAdd (eShl (ld rM) (pn 1)) (pn 1)), .callFn fnFold6,
    -- limb basis: eq(r6 r7, 0) + eq(., 1) Y + eq(., 2) Y^2
    sw rT2 (ld (mRF + 6 * 32)), sw rT3 (ld (mRF + 7 * 32)),
    emul rT0 (eXor (pn 1) (ld rT2)) (eXor (pn 1) (ld rT3)),
    emul rT1 (ld rT2) (eXor (pn 1) (ld rT3)),
    emul rT1 (ld rT1) (pn (1 <<< 64)),
    sw rT0 (eXor (ld rT0) (ld rT1)),
    emul rT1 (eXor (pn 1) (ld rT2)) (ld rT3),
    emul rT1 (ld rT1) (pn (1 <<< 128)),
    sw rT0 (eXor (ld rT0) (ld rT1)),
    emul rT0 (ld rT0) (ld mL1),
    sw rT1 (ld rMu),
    sw rI (pn 8),
    whileDo (eLt (ld rI) (ld rTf)) (seqList [emul rT1 (ld rT1) (ldI mOneR (ld rI)), inc rI]),
    emul rProd (ld rT1) (ld rT0),
    -- hyp = xor_transform(final_coeffs)
    forR rI (ld rNfin) (swI mHyp (ld rI) (ldI mFC (ld rI))),
    sw rK (pn 1),
    whileDo (eLt (ld rK) (ld rNfin)) (seqList [
      forR rI (ld rNfin) (whenDo (eAnd (ld rI) (ld rK))
        (swI mHyp (ld rI) (eXor (ldI mHyp (ld rI)) (ldI mHyp (eXor (ld rI) (ld rK)))))),
      sw rK (eShl (ld rK) (pn 1))]),
    -- dot = Σ_(u < n/2) W_u h_u + zk h_(n/2)
    sw rP (eShr (ld rNfin) (pn 1)),
    emul rAcc (ld rProd) (ldI mHyp (ld rP)),
    forR rI (ld rP) (seqList [
      emul rT0 (ldI mW (ld rI)) (ldI mHyp (ld rI)),
      sw rAcc (eXor (ld rAcc) (ld rT0))]),
    need (eEq (ld rAcc) (ld rClm)) errBaseFold]
}

/-- Proof of work and the sorted, duplicate-free query draw. -/
def fPowQ : EvmFn := {
  name := "_pow_queries"
  body := seqList [
    sw rT0 (cd (pAt (ld rCUR))), advance 8,
    sw mHB (ld rTRS),
    sw (mHB + 32) (eOr (pn (0x504f5731 <<< 224)) (eShl (eShr (ld rT0) (pn 192)) (pn 160))),
    sw rU64 (eShr (eKeccakMem (pn mHB) (pn 44)) (pn 192)), .callFn fnBswap64,
    need (isZ (eAnd (ld rU64) (eSub (eShl (pn 1) (ld rPow)) (pn 1)))) errPow,
    sw rTag (pn 0xf0), sw rSrc (pAt (eSub (ld rCUR) (pn 8))), sw rLen (pn 8), .callFn fnTrAbsorbCd,
    sw rT1 (eSub (ld rD0) (pn 1)),
    sw rT2 (eSub (eShl (pn 1) (ld rT1)) (pn 1)),
    sw rT3 (eAdd (pn 2) (eMul (pn 2) (eGt (ld rT1) (pn 16)))),
    sw rCntA (pn 0), sw rI (pn 0),
    whileDo (eLt (ld rI) (ld rQ)) (seqList [
      .callFn fnTrSqueeze,
      sw rJ (pn 0),
      whileDo (eAnd (eLe (eAdd (ld rJ) (ld rT3)) (pn 32)) (eLt (ld rI) (ld rQ))) (seqList [
        sw rT0 (pn 0),
        forR rK (ld rT3) (sw rT0 (eOr (ld rT0) (eShl
          (eAnd (eShr (ld rSq) (eSub (pn 248) (eShl (eAdd (ld rJ) (ld rK)) (pn 3)))) (pn 0xff))
          (eShl (ld rK) (pn 3))))),
        sw rT0 (eAnd (ld rT0) (ld rT2)),
        .callFn fnInsQ,
        inc rI,
        sw rJ (eAdd (ld rJ) (ld rT3))])])]
}

/-- `STEP_TREE0_LEAVES`. -/
def fTree0 : EvmFn := {
  name := "_tree0_leaves"
  body := seqList [
    sw rT3 (ld rCUR),
    sw rCUR (eAdd (ld rCUR) (eMul (ld rCntA) (pn 80))),
    need (eLe (ld rCUR) (ld rPLEN)) errProofFormat,
    sw rNb (pn mNbA), sw rStep (pn 0), .callFn fnBuildNib,
    -- `fnBuildNib` uses `rT0 .. rT3`
    sw rT3 (eSub (ld rCUR) (eMul (ld rCntA) (pn 80))),
    sw rR0 (ld mRF),
    mstore8 (pn mHB) (pn 0),
    forR rI (ld rCntA) (seqList [
      sw rT0 (eAdd (ld rT3) (eMul (ld rI) (pn 80))),
      calldataCopy (pn (mHB + 1)) (pAt (ld rT0)) (pn 80),
      swI mMH (ld rI) (eKeccakMem (pn mHB) (pn 81)),
      sw rW (eAnd (cd (pAt (ld rT0))) (pn (m128 <<< 128))), .callFn fnToPoly3, sw rT1 (ld rW),
      sw rTwJ (ldI mMI (ld rI)), .callFn fnTw,
      sw rFr (ld rR0), sw rFtw (ld rTw),
      scalTo rT2 (eXor (ld rR0) (ld rTw)) (eXor (eAnd (ld rT1) (pn m64)) (eShr (ld rT1) (pn 64))),
      sw rT2 (eXor (ld rT2) (eAnd (ld rT1) (pn m64))),
      sw rLo (pExt (eAdd (ld rT0) (pn 16))), sw rHi (pExt (eAdd (ld rT0) (pn 40))), .callFn fnFold,
      emul rT1 (ld rGam) (ld rFout),
      swI mA (ld rI) (eOr (eXor (ld rT1) (ld rT2)) (eShl (ldI mMI (ld rI)) (pn 224)))])]
}

/-- `STEP_INNER_TREES`: open, hash and fold every fiber of each inner tree, then climb it. -/
def fInner : EvmFn := {
  name := "_inner_trees"
  body := seqList [
    sw rTree (pn 1),
    whileDo (eLt (ld rTree) (ld rNt)) (seqList [
      sw rStep (eAdd (ld rTree) (eSub (ld rTree) (pn 1))),
      sw rNb (pn mNbB), sw rStep (eAdd (ld rStep) (pn 1)), .callFn fnBuildNib,
      sw rNb (pn mNbA), sw rStep (eSub (ld rStep) (pn 1)), .callFn fnBuildNib,
      sw rR0 (ldI mRF (ld rStep)), sw rR1 (ldI mRF (eAdd (ld rStep) (pn 1))),
      sw rApos (pn 0), sw rNext (pn 0),
      whileDo (eLt (ld rApos) (ld rCntA)) (seqList [
        sw rFib (eShr (ldI mA (ld rApos)) (pn 226)),
        sw rPm (pn 0),
        whileDo (eAnd (eLt (ld rApos) (ld rCntA)) (eEq (eShr (ldI mA (ld rApos)) (pn 226)) (ld rFib))) (seqList [
          sw rT0 (ldI mA (ld rApos)),
          sw rT1 (eAnd (eShr (ld rT0) (pn 224)) (pn 3)),
          swI mF (ld rT1) (eAnd (ld rT0) (pn m192)),
          sw rPm (eOr (ld rPm) (eShl (pn 1) (ld rT1))),
          inc rApos]),
        mstore8 (pn mHB) (pn 1),
        forR rK (pn 4) (ifThenElse (eAnd (eShr (ld rPm) (ld rK)) (pn 1))
          (seqList [
            sw rW (ldI mF (ld rK)), .callFn fnToWire,
            mstore (eAdd (pn (mHB + 1)) (eMul (ld rK) (pn 24))) (ld rW)])
          (seqList [
            mstore (eAdd (pn (mHB + 1)) (eMul (ld rK) (pn 24))) (cd (pAt (ld rCUR))),
            swI mF (ld rK) (pExt (ld rCUR)),
            advance 24])),
        swI mMI (ld rNext) (ld rFib),
        swI mMH (ld rNext) (eKeccakMem (pn mHB) (pn 97)),
        sw rNb (pn mNbA),
        sw rTwJ (eShl (ld rFib) (pn 1)), .callFn fnTw, sw rT2 (ld rTw),
        sw rTwJ (eAdd (ld rTwJ) (pn 1)), .callFn fnTw,
        sw rFr (ld rR0), sw rLo (ld mF), sw rHi (ld (mF + 32)), sw rFtw (ld rT2), .callFn fnFold,
        sw rU0 (ld rFout),
        sw rLo (ld (mF + 64)), sw rHi (ld (mF + 96)), sw rFtw (ld rTw), .callFn fnFold,
        sw rU1 (ld rFout),
        sw rNb (pn mNbB), sw rTwJ (ld rFib), .callFn fnTw,
        sw rFr (ld rR1), sw rLo (ld rU0), sw rHi (ld rU1), sw rFtw (ld rTw), .callFn fnFold,
        swI mA (ld rNext) (eOr (ld rFout) (eShl (ld rFib) (pn 224))),
        inc rNext]),
      need (ld rNext) errMerkle,
      sw rCntA (ld rNext),
      sw rHt (eSub (eSub (ld rD0) (ld rStep)) (pn 2)),
      sw rMC (ld rNext), sw rRoot (ldI mRoots (ld rTree)), .callFn fnClimb,
      inc rTree])]
}

/-- `STEP_FINAL_CHECK`: encode the final polynomial (additive FFT over the last coset steps) and
compare every active value. -/
def fFinal : EvmFn := {
  name := "_final_check"
  body := seqList [
    need (eEq (ld rCUR) (ld rPLEN)) errProofFormat,
    forR rK (ld rCode) (seqList [
      sw rT0 (eShr (ld rK) (eSub (ld rDf) (ld rFv))), sw rT1 (pn 0),
      forR rJ (ld rFv) (sw rT1 (eOr (eShl (ld rT1) (pn 1)) (eAnd (eShr (ld rT0) (ld rJ)) (pn 1)))),
      swI mMI (ld rK) (ldI mFC (ld rT1))]),
    sw rSrcA (pn mMI), sw rDstA (pn mMH),
    sw rM (ld rFv),
    whileDo (ld rM) (seqList [
      dec rM,
      sw rStep (eAdd (ld rTf) (ld rM)), sw rNb (pn mNbA), .callFn fnBuildNib,
      sw rH (eSub (eSub (ld rDf) (ld rM)) (pn 1)),
      forR rI (eShr (ld rCode) (pn 1)) (seqList [
        sw rT2 (eAdd (eShl (eShr (ld rI) (ld rH)) (eAdd (ld rH) (pn 1)))
          (eAnd (ld rI) (eSub (eShl (pn 1) (ld rH)) (pn 1)))),
        sw rTwJ (ld rI), .callFn fnTw,
        sw rT3 (ldD (ld rSrcA) (eAdd (ld rT2) (eShl (pn 1) (ld rH)))),
        scalTo rT0 (ld rT3) (ld rTw),
        sw rT0 (eXor (ld rT0) (ldD (ld rSrcA) (ld rT2))),
        swD (ld rDstA) (eShl (ld rI) (pn 1)) (ld rT0),
        swD (ld rDstA) (eAdd (eShl (ld rI) (pn 1)) (pn 1)) (eXor (ld rT0) (ld rT3))]),
      sw rT0 (ld rSrcA), sw rSrcA (ld rDstA), sw rDstA (ld rT0)]),
    need (ld rCntA) errFinalPoly,
    forR rI (ld rCntA) (seqList [
      sw rT0 (ldI mA (ld rI)), sw rT1 (eShr (ld rT0) (pn 224)),
      need (eLt (ld rT1) (ld rCode)) errFinalPoly,
      need (eEq (ldD (ld rSrcA) (ld rT1)) (eAnd (ld rT0) (pn m192))) errFinalPoly])]
}

/-- `(tier, log_inv_rate, queries, pow_bits)` of the `Ext3`-layout tiers. -/
def tierParams : List (Nat × Nat × Nat × Nat) :=
  [(1, 3, 195, 16), (3, 4, 174, 20), (4, 4, 59, 20), (5, 4, 43, 22)]

/-- `(word_vars, code_word_vars, final_vars, num_trees)` of `BaseFoldParams::everyday80`
(pad 9, fold schedule `1, 2, 2, ...`). -/
def wvParams : List (Nat × Nat × Nat × Nat) :=
  [(8, 11, 2, 5), (9, 11, 2, 5), (10, 12, 3, 5), (11, 13, 2, 6), (12, 14, 3, 6), (13, 15, 2, 7), (14, 16, 3, 7)]

def dbgAt (n : Nat) : EvmStmt := whenDo (eEq (ld rStop) (pn n)) (.callFn fnDbg)

/-- The commitment phases on the `(state, proof)` calldata. -/
def fPcs : EvmFn := {
  name := "_pcs"
  body := seqList [
    -- calldata: state words at 4, the `bytes` offset at 4 + 43 * 32
    need (eGe eCalldataSize (pn 1412)) errProofFormat,
    calldataCopy (pn mHO) (pn 4) (pn (40 * 32)),
    sw rTRS (cd (pn 1284)), sw rTRC (cd (pn 1316)), sw rCUR (cd (pn 1348)),
    sw rT0 (cd (pn 1380)),
    need (eLt (ld rT0) eCalldataSize) errProofFormat,
    sw rPLEN (cd (eAdd (pn 4) (ld rT0))), sw rP0 (eAdd (pn 36) (ld rT0)),
    need (eAnd (eLt (ld rPLEN) (pn (2 ^ 32))) (eLe (eAdd (ld rP0) (ld rPLEN)) eCalldataSize)) errProofFormat,
    need (eAnd (eLt (ld rTRC) (pn (2 ^ 32))) (eLe (ld rCUR) (ld rPLEN))) errProofFormat,
    need (eGe (ld rPLEN) (pn 44)) errProofFormat,
    -- field words are canonical packed Ext3
    forR rI (pn 40) (whenDo (eOr (eLt (ld rI) (pn 6)) (eGt (ld rI) (pn 19)))
      (need (eLt (ldI mHO (ld rI)) (pn (2 ^ 192))) errProofFormat)),
    -- BaseFoldParams::for_tier(tier, wv)
    sw rLir (pn 0),
    seqList (tierParams.map fun (t, lir, q, pw) => whenDo (eEq (ld hoTier) (pn t))
      (seqList [sw rLir (pn lir), sw rQ (pn q), sw rPow (pn pw)])),
    need (ld rLir) errProofFormat,
    sw rCwv (pn 0),
    seqList (wvParams.map fun (wv, c, f, n) => whenDo (eEq (ld hoWv) (pn wv))
      (seqList [sw rCwv (pn c), sw rFv (pn f), sw rNt (pn n)])),
    need (ld rCwv) errProofFormat,
    need (eAnd (eAnd (eAnd (eEq (ld hoCwv) (ld rCwv)) (eEq (ld hoFinalVars) (ld rFv)))
      (eAnd (eEq (ld hoTrees) (ld rNt)) (eEq (ld hoQueries) (ld rQ))))
      (eAnd (eAnd (eEq (ld hoPow) (ld rPow)) (eEq (ld hoLir) (ld rLir))) (eEq (ld hoPad) (pn 9)))) errProofFormat,
    sw rWv (ld hoWv),
    sw rD0 (eAdd (ld rCwv) (ld rLir)),
    sw rTf (eSub (ld rCwv) (ld rFv)),
    sw rNfin (eShl (pn 1) (ld rFv)),
    sw rZl (eSub (ld rCwv) (pn 1)),
    sw rDf (eAdd (ld rFv) (ld rLir)),
    sw rCode (eShl (pn 1) (ld rDf)),
    -- tables
    .callFn fnInitPhi,
    .callFn fnInitPI,
    blob mDomW (pack8 domW), blob mDomG (pack8 domG), blob mK0 pXk,
    -- phases
    .callFn fnRing, dbgAt 1,
    .callFn fnSum, dbgAt 2,
    .callFn fnW, .callFn fnWFin, dbgAt 3,
    .callFn fnPowQ, dbgAt 4,
    .callFn fnShifts, .callFn fnTree0, dbgAt 5,
    sw rHt (eSub (ld rD0) (pn 1)), sw rMC (ld rCntA), sw rRoot (ld mRoots), .callFn fnClimb, dbgAt 6,
    .callFn fnInner, dbgAt 7,
    .callFn fnFinal,
    returnWords [pn 1]]
}

def pcsFns : Array EvmFn :=
  #[fSlot, fSqr, fScal, fToWire, fInitPI, fTw, fBuildNib, fShifts, fFold, fDbg, fClimb, fInsQ,
    fFold6, fRing, fSum, fW, fWFin, fPowQ, fTree0, fInner, fFinal, fPcs]

/-- `pcsVerify(uint256[43] state, bytes proof) returns (bool)`; `pcsDebug(state, proof, stop)`
returns the phase registers after phase `stop` (`1 ..= 7`). -/
def keccakSlabPcsProg : EvmProg := {
  fns := kernelFns ++ pcsFns
  main := selectorDispatch [
    ("pcsVerify(uint256[43],bytes)", seqList [sw rStop (pn 0xff), .callFn fnPcs]),
    ("pcsDebug(uint256[43],bytes,uint256)", seqList [sw rStop (cd (pn 1412)), .callFn fnPcs])
  ] (revertErr "InvalidTerms()")
}

#guard pcsFns.size + kernelCount - 1 == fnPcs
#guard match keccakSlabPcsProg.compile with | .ok c => c.size ≤ maxCodeSize | .error _ => false

/-! ## 7. Kernel test program -/

/-- The new field kernels on their own, for known-answer runs. -/
def pcsKernelProg : EvmProg := {
  fns := kernelFns ++ #[fSlot, fSqr, fScal, fToWire, fInitPI]
  main := selectorDispatch [
    ("sqr(uint256)", seqList [sw rEA (cd (pn 4)), .callFn fnSqr, returnWords [ld rER]]),
    ("scal(uint256,uint256)", seqList [sw rEA (cd (pn 4)), sw rEB (cd (pn 36)), .callFn fnScal,
      returnWords [ld rER]]),
    ("toWire(uint256)", seqList [.callFn fnInitPI, sw rW (cd (pn 4)), .callFn fnToWire, returnWords [ld rW]])
  ] (revertErr "InvalidTerms()")
}

def callSqr (a : Nat) : Option Nat :=
  (runProg pcsKernelProg (sel "sqr(uint256)" ++ w32 a)).bind fun o => (outWords o).head?
def callScal (a s : Nat) : Option Nat :=
  (runProg pcsKernelProg (sel "scal(uint256,uint256)" ++ w32 a ++ w32 s)).bind fun o => (outWords o).head?

-- The bytecode squaring and scalar product are `extMulP` on polynomial-basis images.
#guard (((chunk3 Kat.extA).take 3).map phi3 ++ [2 ^ 192 - 1]).all fun a =>
  callSqr a == some (extMulP a a)
#guard ((((chunk3 Kat.extA).zip Kat.gf64B).take 3).map (fun (a, s) => (phi3 a, phi s)) ++
    [(2 ^ 192 - 1, 2 ^ 64 - 1)]).all fun (a, s) =>
  callScal a s == some (extMulP a s)
-- The wire model: tower bytes of `phi^-1`, read back by `wireExt3`.
#guard (chunk3 Kat.extA).all fun a => wireExt3 (ext3Word (phiInv3 (phi3 a)) 0) == a

/-! ## 8. Refinement -/

/-- **The emitted bytecode runs the program** (`evmCompile_sound_jaune_exit`). -/
theorem keccakSlabPcsProg_refines (code : ByteArray) (hComp : keccakSlabPcsProg.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (keccakSlabPcsProg.eval ctx s) :=
  evmCompile_sound_jaune_exit keccakSlabPcsProg code hComp ctx hCode s hEmpty

end Dreggference.Evm.KeccakSlab.Pcs
