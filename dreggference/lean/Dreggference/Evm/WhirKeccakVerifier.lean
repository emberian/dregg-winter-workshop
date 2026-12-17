-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dreggference.Evm.WhirKeccakKatData
import Dsig.Tactics.StdAxioms

/-!
# `Dreggference.Evm.WhirKeccakVerifier` — the EVM verifier of `Keccak256` WHIR openings

Emits `WhirKeccakVerifier.bin` and `WhirKeccakVerifierWide.bin`: Lean-authored Cancun EVM bytecode
that verifies a complete `dsig-whir` opening in the `Keccak256` hash mode (`dsig_whir::evm`),
transparent or zero-knowledge, byte-compatible with the Rust prover. Both are `whirKeccakProgFor`
over a list of the schedules of `dsig_whir::evm::EVM_PLANS` (the deployed `2^16`-variable
`Johnson106`/`Johnson128` ones, and the comparison ones), split to fit EIP-170; the verifying key
digest selects one.

## The statement

`verifyReceipt(bytes32 vkDigest, bytes32 statementsRoot, bytes proof)` returns `true` when `proof`
(the calldata layout of `dsig_whir::evm::encode_calldata`) is a valid opening, under the schedule
whose `keccak256(descriptor)` is `vkDigest`, of a commitment root at the claims both carried in
`proof`, with the Fiat–Shamir transcript started as

```text
KeccakChannel::evm(); absorb("dreggfi/statements", statementsRoot); verify(...)
```

so the proof is bound to `statementsRoot`. Any other input reverts with a custom error.
`verifyWhirOpening` runs the same checks and returns `keccak256(root || nclaims || claims)`, the
digest of what was opened (`root || tree_nonce || ...` with zero knowledge). The opening is a
polynomial-commitment opening: what the claims mean is the caller's statement, not this contract's.

## What is checked (every step of `dsig_whir::verify`)

* the transcript: context, parameters, commitment, claims, out-of-domain samples, every sumcheck
  message, every next root and its out-of-domain answers, the final polynomial, every proof-of-work
  nonce (its squeezed word must have `grind` low zero bits) and every query squeeze;
* every round's Merkle multi-opening (`KECCAK256` leaves and nodes, Steiner-deduplicated siblings
  in `MerkleTree::open` order, the declared query and sibling counts);
* every queried fiber's fold at the round's challenges, entering the next round's claim (and, in
  the last round, equal to the final polynomial at the fiber's point);
* the final weighted sum of every claim, out-of-domain and shift constraint against the running
  sumcheck claim;
* with zero knowledge (`dsig_whir::zk`): the commitment's tree nonce, the claims on the blinded
  polynomial `(z, 0)` (one blinding variable), the mask claim `mu` absorbed before `beta` is drawn
  and `SIGMA += beta mu`, every round-0 leaf hashed as `tree_nonce || salt || values || R(y)` and its
  shift value taken as `Fold + beta R(y)`;
* canonical limbs (`< p`) everywhere a field element is read, and an exact proof length.

## Field arithmetic

`F_p`, `p = 2^61 - 2^54 + 1`, with `ADDMOD` / `MULMOD`, and `Ext5 = F_p[X] / (X^5 - X - 5)`.

* An `Ext5` product (`fExtMul`) is 25 plain `MUL`s summed lazily (each `< 2^122`, at most nine per
  coefficient), folded with `X^5 = X + 5` and reduced with five `MOD`s: about 585 gas.
* Round 0's fold of a base-field fiber (`difBody`) never touches `Ext5`: it is multilinear in the
  round's challenges with base-field coefficients, so an unrolled decimation-in-frequency pass with
  the query's twiddles `x_0^-(2^i) zeta^-(j 2^i)` produces them, and one dot product with the
  round's table `2^-k prod_{i in m} r_i` (`fFoldDot`) finishes it.
* A later round shares each challenge's multiplication matrix across every queried fiber.
  The three packed dot products for a node use 15 integer multiplications. The `1/2` of
  every level is dropped and `2^-k` applied once.
* At the terminal check, all shift points share a table of short packed equality
  polynomials, one per group of later challenges. Each block has 4 or 8 coefficients.
* `Ext5`-by-base dot products and the final polynomial at base points (`fHornerBase`) run on packed
  lanes: two limbs per word (`c0 | c1 << 128`), three `MUL`s per term, one reduction at the end.
* A query's `x_0^-1 = w^-q` and `y = w^(2^k q)` come from one table of powers of `gen 32`,
  shared by all rounds. Exponents are shifted to that group and reduced to 32 bits by lookup.

See `WhirKeccakEvmBench` for gas on real transparent and zero-knowledge openings.

## Known answers

`WhirKeccakKatData` (written by `dsig-whir`'s `evm_whir_fixtures` example) holds the schedules,
their verifying key digests, `Ext5` products and channel states. The `#guard`s below check the
descriptor and digest of every schedule, the channel, and the `Ext5` product kernel through
`EvmProg.eval`; the whole verifier runs in Foundry on the real proofs
(`dreggference/evm/test/WhirKeccakEvmBench.t.sol`).
-/

namespace Dreggference.Evm.WhirKeccak

set_option autoImplicit false

open Dreggference.Evm EvmDsl

/-! ## 1. Constants and models -/

def P : Nat := 2 ^ 61 - 2 ^ 54 + 1
def INV2 : Nat := (P + 1) / 2
def mask61 : Nat := 2 ^ 61 - 1
def mask64 : Nat := 2 ^ 64 - 1
/-- A multiple of `p` above every unreduced fold value (`< 2^9 p`), added before a subtraction. -/
def KP : Nat := P * 2 ^ 10

/-- `b^e mod m` by square-and-multiply over the 64 low bits of `e`. -/
def powMod (b e m : Nat) : Nat :=
  (List.range 64).foldl (fun (acc, sq) i => (if e.testBit i then acc * sq % m else acc, sq * sq % m)) (1, b % m) |>.1

/-- `GENERATOR^127`, a primitive `2^54`-th root of unity (`Fp::two_adic_generator(54)`). -/
def rootTop : Nat := powMod 3 127 P

/-- `Fp::two_adic_generator(ld)`. -/
def gen (ld : Nat) : Nat := powMod rootTop (2 ^ (54 - ld)) P

def invP (x : Nat) : Nat := powMod x (P - 2) P

/-- `Ext5` product modulo `X^5 - X - 5`, limbs in order. -/
def extMulModel (a b : List Nat) : List Nat :=
  let d := (List.range 9).map fun k =>
    (List.range 5).foldl (fun acc i => if i ≤ k ∧ k - i < 5 then acc + a.getD i 0 * b.getD (k - i) 0 else acc) 0
  let dk (k : Nat) := d.getD k 0
  [(dk 0 + 5 * dk 5) % P, (dk 1 + dk 5 + 5 * dk 6) % P, (dk 2 + dk 6 + 5 * dk 7) % P,
   (dk 3 + dk 7 + 5 * dk 8) % P, (dk 4 + dk 8) % P]

/-- A label left-aligned in a 32-byte word. -/
def labelNat (s : String) : Nat :=
  let bs := asciiBytes s
  bytesToNatBE (bs ++ List.replicate (32 - bs.length) 0)

def le64 (x : Nat) : List UInt8 := (natToBytesBE 8 x).reverse

/-- `WhirParams::descriptor_for::<Keccak256>()` of a non-zero-knowledge schedule. -/
def descriptor (p : Kat.Profile) : List UInt8 :=
  let n := p.numVars
  let r := p.rounds
  -- code dimensions: `2^n + blind cells`, then `ceil(dim / 2^k)` per round
  let dims := (r.foldl (fun (acc : List Nat × Nat) (k, _, _, _) => (acc.1 ++ [acc.2], (acc.2 + 2 ^ k - 1) / 2 ^ k))
    ([], 2 ^ n + p.blindCells))
  let rounds := (r.zip dims.1).flatMap fun ((k, ld, q, oodn), dim) => le64 k ++ le64 ld ++ le64 dim ++ le64 q ++ le64 oodn
  asciiBytes "dsig-whir/v1" ++ le64 n ++ le64 (if p.zk then 1 else 0) ++ le64 p.regimeTag ++ le64 p.vars ++
    le64 p.blindCells ++ le64 p.maskDim ++
    le64 p.ood0 ++ le64 r.length ++ rounds ++ le64 p.finalVars ++ le64 dims.2 ++
    (if p.grind > 0 then asciiBytes "whir/pow" ++ r.flatMap (fun _ => le64 p.grind) else []) ++
    asciiBytes "whir/hash/keccak256-be"

def vkOf (p : Kat.Profile) : Nat := bytesToNatBE (keccak256Bytes (descriptor p))

/-- `KeccakChannel::evm()`. -/
def chanH0 : Nat := bytesToNatBE (keccak256Bytes (asciiBytes "dsig-whir/keccak256-channel/v1" ++ asciiBytes "dsig-whir/evm"))

/-! ## 2. Memory map -/

/-- Scalar variable `i`: `0x1000 + 32 i` for the first 64, then `0x0700 + 32 (i - 64)` (the
DSL's scratch arena above `0x0700` is unused here). -/
def V (i : Nat) : Nat := if i < 64 then 0x1000 + 32 * i else 0x0700 + 32 * (i - 64)

def vUSED := 0
def vW := 1
def vX := 2
def vDST := 3
def vLBL := 4
def vSRC := 5
def vLEN := 6
def vCUR := 7
def vPEND := 8
def vP0 := 9
def vN := 10
def vFV := 11
def vFDIM := 12
def vOOD0 := 13
def vNR := 14
def vGRIND := 15
def vNCL := 16
def vRI := 17
def vRN := 18
def vK := 19
def vLD := 20
def vQ := 21
def vOODN := 22
def vHEIGHT := 23
def vWIDTH := 24
def vNQ := 25
def vNSIB := 26
def vLEAVES := 27
def vSIB := 28
def vLB := 29
def vROOT := 30
def vNEXTROOT := 31
def vI := 32
def vJ := 33
def vS := 34
def vT := 35
def vNOODP := 36
def vNT := 37
def vXINV := 38
def vSCALE := 40
def vHALF := 41
def vFLEN := 42
def vFI := 43
def vRPTR := 44
def vMCNT := 45
def vMK := 46
def vMOUT := 47
def vMUSED := 48
def vMNODE := 49
def vY := 50
def vE := 51
def vPA := 52
def vPB := 53
def vTMP := 54
def vTMP2 := 55
def vCTX := 56
def vVK := 57
def vPID := 58
def vNOMS := 59
def vTPTR := 60
def vZINV0 := 61
def vINV2K := 62
def vU := 63

def vM := 64
def vZK := 65
def vNONCE := 66
def vLBV := 67
def vZOFF := 68
def vZH := 69

/-- `Ext5` register `i` (`0x1800 + 160 i`). -/
def X (i : Nat) : Nat := 0x1800 + 160 * i

def EA := X 0
def EB := X 1
def EC := X 2
def SIGMA := X 3
def GAMMA := X 4
def COEF := X 5
def T1 := X 6
def T2 := X 7
def T3 := X 8
def T4 := X 9
def ACC := X 10
def HP := X 11
def PV := X 12
def SUM := X 13
def VV := X 14
def FF := X 15
/-- The mask-line challenge of a zero-knowledge opening. -/
def BETA : Nat := 0x0a00

/-- Node-hash scratch (64 bytes). -/
def NODE : Nat := 0x1e00
/-- Round table: per round `(fold, logDomain, queries, oodNext, zeta^-1, 2^-fold)`, eight words a row. -/
def RT : Nat := 0x2640
/-- Sumcheck challenges, then `1 - r` and `2 r - 1` (`Ext5` arrays). -/
def RALL : Nat := 0x2e40
def RA : Nat := 0x3840
def RB : Nat := 0x4240
/-- Transcript buffer: `h`, the label word, then the absorbed data (up to 1472 bytes). -/
def TB : Nat := 0x4c40
def TBEND : Nat := 0x5240
/-- The final polynomial (`Ext5`, at most `maxFinal`). -/
def FINAL : Nat := 0x5240
/-- A leaf's bytes, to hash (at most `maxLeafBytes`). -/
def LEAF : Nat := 0x6640
/-- Round-0 base values of the fiber being folded (at most 32 words). -/
def BV : Nat := 0x6840
/-- The fiber being folded, round 0's challenge tensor, or the final polynomial being folded at a
claim point (`Ext5`, at most 32). -/
def FB : Nat := 0x6c40
/-- Sorted distinct queries, then the Merkle level's node indices and digests (`maxQueries` each). -/
def QA : Nat := 0xb920
def MI : Nat := 0xcc20
def MD : Nat := 0xdf40
/-- Out-of-domain points (`Ext5`, at most 8). -/
def OMS : Nat := 0x8040
/-- The final polynomial packed for base-point evaluation: per coefficient
`c0 | c1 << 128, c2 | c3 << 128, c4` (three words). -/
def FPK : Nat := 0x8540
/-- Round 0's `2^-k R(bitrev p)` packed the same way, `R(m) = prod_{i in m} r_i`. -/
def TPK : Nat := 0x9140
/-- The round's `zeta^-j` and the per-query twiddles `x_0^-1 zeta^-j` (16 words each). -/
def ZT : Nat := 0x9d40
def WT : Nat := 0x9f40
/-- One table of powers of `gen 32`, eight windows of 16 words each. -/
def POWERS : Nat := 0xa140
/-- Constraint terms, eight words each: `kind, offset, coef (5), point`. -/
def TERMS : Nat := 0xf240

def maxQueries : Nat := 152
def maxFinal : Nat := 32
def maxOod : Nat := 8
/-- Sumcheck challenges in all (`RALL`, `RA`, `RB`). -/
def maxChal : Nat := 16
/-- Bytes of one leaf (`LEAF`). -/
def maxLeafBytes : Nat := 512
#guard POWERS + 8 * 16 * 32 ≤ QA
#guard QA + maxQueries * 32 ≤ MI
#guard MI + (maxQueries + 1) * 32 ≤ MD
#guard QA + 32 * (maxChal + 1) ≤ MI
#guard TPK + 3 * 480 ≤ ZT

/-! ## 3. Raw stack helpers and expression sugar -/

def op (b : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat b))
def dupN (i : Nat) : EvmStmt := op (0x7f + i)
def swapN (i : Nat) : EvmStmt := op (0x8f + i)
def popS : EvmStmt := op 0x50
def opAdd : EvmStmt := op 0x01
def opMul : EvmStmt := op 0x02
def opMod : EvmStmt := op 0x06
def opMstore : EvmStmt := op 0x52
def opMload : EvmStmt := op 0x51
def opAnd : EvmStmt := op 0x16
def opShr : EvmStmt := op 0x1c
def opLt : EvmStmt := op 0x10
def opSub : EvmStmt := op 0x03
def opMulMod : EvmStmt := op 0x09
def M128 : Nat := 2 ^ 128 - 1
def opOr : EvmStmt := op 0x17
def opXor : EvmStmt := op 0x18
def opEq : EvmStmt := op 0x14
def opGt : EvmStmt := op 0x11
def opShl : EvmStmt := op 0x1b
def opCdLoad : EvmStmt := op 0x35
def opKeccak : EvmStmt := op 0x20
def opIsZero : EvmStmt := op 0x15

def pP : EvmStmt := pushNat P
def ld (a : Nat) : EvmStmt := eMload (pushNat a)
def st (a : Nat) (v : EvmStmt) : EvmStmt := mstore (pushNat a) v
def gv (i : Nat) : EvmStmt := ld (V i)
def sv (i : Nat) (e : EvmStmt) : EvmStmt := st (V i) e
def inc (i : Nat) (k : Nat := 1) : EvmStmt := sv i (eAdd (gv i) (pushNat k))
def dec (i : Nat) : EvmStmt := sv i (eSub (gv i) (pushNat 1))
def addMod (a b : EvmStmt) : EvmStmt := eAddMod a b pP
def mulMod (a b : EvmStmt) : EvmStmt := eMulMod a b pP
def subMod (a b : EvmStmt) : EvmStmt := eAddMod a (eSub pP b) pP

/-- `a + k` with the constant folded when `a` is a constant push. -/
def addrOff (a : EvmStmt) (k : Nat) : EvmStmt :=
  if k = 0 then a else
  match a with
  | .prim (.pushBytes bs) => pushNat (bytesToNatBE bs + k)
  | .prim (.coreOp o) => if o = 0x5f then pushNat k else eAdd a (pushNat k)
  | _ => eAdd a (pushNat k)

/-- Element `i` of a word array at `base`. -/
def wAt (base : Nat) (i : EvmStmt) : EvmStmt := eAdd (pushNat base) (eShl i (pushNat 5))
/-- Element `i` of an `Ext5` array at `base`. -/
def xAt (base : Nat) (i : EvmStmt) : EvmStmt := eAdd (pushNat base) (eMul i (pushNat 160))

def forUp (i : Nat) (start bound body : EvmStmt) : EvmStmt :=
  seqList [sv i start, whileDo (eLt (gv i) bound) (seqList [body, inc i])]

/-- Limb `l` of the `Ext5` at address `a`. -/
def lm (a : EvmStmt) (l : Nat) : EvmStmt := addrOff a (32 * l)
def xld (a : EvmStmt) (l : Nat) : EvmStmt := eMload (lm a l)
def limbs (f : Nat → EvmStmt) : EvmStmt := seqList ((List.range 5).map f)

def xAdd (d a b : EvmStmt) : EvmStmt := limbs fun l => mstore (lm d l) (addMod (xld a l) (xld b l))
def xSub (d a b : EvmStmt) : EvmStmt := limbs fun l => mstore (lm d l) (subMod (xld a l) (xld b l))
def xMulB (d a s : EvmStmt) : EvmStmt := limbs fun l => mstore (lm d l) (mulMod (xld a l) s)
def xCopy (d a : EvmStmt) : EvmStmt := mcopy d a (pushNat 160)
def xZero (d : EvmStmt) : EvmStmt := limbs fun l => mstore (lm d l) (pushNat 0)
def xOne (d : EvmStmt) : EvmStmt := limbs fun l => mstore (lm d l) (pushNat (if l = 0 then 1 else 0))
/-- `1` when the two `Ext5` values are equal. -/
def xEq (a b : EvmStmt) : EvmStmt :=
  eIsZero ((List.range 5).foldl (fun acc l => eOr acc (eXor (xld a l) (xld b l))) (pushNat 0))

def c (n : Nat) : EvmStmt := pushNat n

/-! ## 4. The `Ext5` product kernel -/

/-- `x_i * y_j` with `a0..a4 b0..b4` at the bottom and `e` words above them. -/
def prodAt (i j e : Nat) : List EvmStmt := [dupN (10 - i + e), dupN (5 - j + e + 1), opMul]

/-- `sum x_i y_j` over `pairs`, leaving one word (`e` words above the operands before). -/
def sumProds (pairs : List (Nat × Nat)) (e : Nat) : List EvmStmt :=
  match pairs with
  | [] => [pushNat 0]
  | (i, j) :: rest => prodAt i j e ++ rest.flatMap (fun (i, j) => prodAt i j (e + 1) ++ [opAdd])

/-- Reduce the word on top and store it at `addr`. -/
def reduceStore (addr : Nat) : List EvmStmt := [pP, swapN 1, opMod, pushNat addr, opMstore]

/-- `fn 0`: `EC := EA * EB`. Raw coefficients `d_k = sum_{i + j = k} a_i b_j` stay below
`2^125`; `d_5..d_8` sit on the stack while `c_0..c_4` are formed with `X^5 = X + 5`
(`c_0 = d_0 + 5 d_5`, `c_1 = d_1 + d_5 + 5 d_6`, ..., `c_4 = d_4 + d_8`, each `< 2^128`). -/
def fExtMul : EvmFn := {
  name := "_ext_mul"
  body := seqList (
    ((List.range 5).map fun i => ld (EA + 32 * i)) ++
    ((List.range 5).map fun j => ld (EB + 32 * j)) ++
    sumProds [(1, 4), (2, 3), (3, 2), (4, 1)] 0 ++
    sumProds [(2, 4), (3, 3), (4, 2)] 1 ++
    sumProds [(3, 4), (4, 3)] 2 ++
    sumProds [(4, 4)] 3 ++
    -- stack: a b d5 d6 d7 d8; with the partial c on top, d8 = 2, d7 = 3, d6 = 4, d5 = 5
    sumProds [(0, 0)] 4 ++ [dupN 5, pushNat 5, opMul, opAdd] ++ reduceStore EC ++
    sumProds [(0, 1), (1, 0)] 4 ++ [dupN 5, opAdd, dupN 4, pushNat 5, opMul, opAdd] ++ reduceStore (EC + 32) ++
    sumProds [(0, 2), (1, 1), (2, 0)] 4 ++ [dupN 4, opAdd, dupN 3, pushNat 5, opMul, opAdd] ++ reduceStore (EC + 64) ++
    sumProds [(0, 3), (1, 2), (2, 1), (3, 0)] 4 ++ [dupN 3, opAdd, dupN 2, pushNat 5, opMul, opAdd] ++
      reduceStore (EC + 96) ++
    sumProds [(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)] 4 ++ [dupN 2, opAdd] ++ reduceStore (EC + 128) ++
    List.replicate 14 popS)
}

def fnExtMul : Nat := 0

/-- `d := a * b` through the kernel (any of `d, a, b` may alias). -/
def xMul (d a b : EvmStmt) : EvmStmt :=
  seqList [xCopy (c EA) a, xCopy (c EB) b, .callFn fnExtMul, xCopy d (c EC)]

/-! ## 5. The channel -/

def fnDrawWord : Nat := 1
def fnDrawFp : Nat := 2
def fnDrawExt : Nat := 3
def fnAbsorbCd : Nat := 4
def fnAbsorbBuf : Nat := 5
def fnLoadExt : Nat := 6

/-- `fn 1`: `W :=` the next 64-bit word (`h := keccak256(h)` when the four of `h` are drawn). -/
def fDrawWord : EvmFn := {
  name := "_draw_word"
  body := seqList [
    whenDo (eEq (gv vUSED) (c 4)) (seqList [st TB (eKeccakMem (c TB) (c 32)), sv vUSED (c 0)]),
    sv vW (eAnd (eShr (ld TB) (eSub (c 192) (eShl (gv vUSED) (c 6)))) (c mask64)),
    inc vUSED]
}

/-- `fn 2`: `X :=` a base-field challenge (rejection sampling on the low 61 bits). -/
def fDrawFp : EvmFn := {
  name := "_draw_fp"
  body := seqList [
    sv vX (c P),
    whileDo (eIsZero (eLt (gv vX) (c P))) (seqList [.callFn fnDrawWord, sv vX (eAnd (gv vW) (c mask61))])]
}

/-- `fn 3`: the `Ext5` at `DST :=` a challenge. -/
def fDrawExt : EvmFn := {
  name := "_draw_ext"
  body := limbs fun l => seqList [.callFn fnDrawFp, mstore (lm (gv vDST) l) (gv vX)]
}

/-- `fn 4`: absorb `(LBL, calldata[SRC .. SRC + LEN])`. -/
def fAbsorbCd : EvmFn := {
  name := "_absorb_cd"
  body := seqList [
    require (eLe (gv vLEN) (c (TBEND - TB - 64))) "AbsorbTooLong()",
    calldataCopy (c (TB + 64)) (gv vSRC) (gv vLEN),
    st (TB + 32) (gv vLBL),
    st TB (eKeccakMem (c TB) (eAdd (gv vLEN) (c 64))),
    sv vUSED (c 4)]
}

/-- `fn 5`: absorb `(LBL, memory[TB + 64 .. TB + 64 + LEN])`. -/
def fAbsorbBuf : EvmFn := {
  name := "_absorb_buf"
  body := seqList [
    st (TB + 32) (gv vLBL),
    st TB (eKeccakMem (c TB) (eAdd (gv vLEN) (c 64))),
    sv vUSED (c 4)]
}

/-- `fn 6`: the `Ext5` at `DST :=` the canonical limbs at `calldata[SRC .. SRC + 40]`. -/
def fLoadExt : EvmFn := {
  name := "_load_ext"
  body := seqList (
    -- stack: src dst bad. Validate once after ORing the five flags.
    [gv vSRC, gv vDST, c 0] ++
    ((List.range 5).flatMap fun l =>
      [dupN 3, c (8*l), opAdd, opCdLoad, c 192, opShr,
       c (P-1), dupN 2, opGt, swapN 1, dupN 4, c (32*l), opAdd, opMstore, opOr]) ++
    [.ifNz (revertErr "NonCanonical()") .skip, popS, popS])
}

def absorbCd (label : String) (src len : EvmStmt) : EvmStmt :=
  seqList [sv vLBL (c (labelNat label)), sv vSRC src, sv vLEN len, .callFn fnAbsorbCd]

def absorbBuf (label : String) (len : EvmStmt) : EvmStmt :=
  seqList [sv vLBL (c (labelNat label)), sv vLEN len, .callFn fnAbsorbBuf]

def drawExt (dst : EvmStmt) : EvmStmt := seqList [sv vDST dst, .callFn fnDrawExt]
def loadExt (dst src : EvmStmt) : EvmStmt := seqList [sv vDST dst, sv vSRC src, .callFn fnLoadExt]

/-! ## 6. Sumcheck, proof of work and queries -/

def fnSumcheck : Nat := 7
def fnPowSample : Nat := 8

/-- `fn 7`: one sumcheck step on the message at `CUR`: absorb `(c0, c2)`, draw `r` into
`RALL[RN]`, `SIGMA := c0 + r (c1 + r c2)` with `c1 = SIGMA - 2 c0 - c2`. -/
def fSumcheck : EvmFn := {
  name := "_sumcheck"
  body := seqList [
    absorbCd "whir/sumcheck" (gv vCUR) (c 80),
    loadExt (c T1) (gv vCUR),
    loadExt (c T2) (eAdd (gv vCUR) (c 40)),
    drawExt (xAt RALL (gv vRN)),
    xSub (c T3) (c SIGMA) (c T1), xSub (c T3) (c T3) (c T1), xSub (c T3) (c T3) (c T2),
    xMul (c T4) (xAt RALL (gv vRN)) (c T2),
    xAdd (c T4) (c T3) (c T4),
    xMul (c T4) (xAt RALL (gv vRN)) (c T4),
    xAdd (c SIGMA) (c T1) (c T4),
    inc vRN, inc vCUR 80]
}

/-- `fn 8`: the nonce at `CUR` (when the schedule grinds) must leave `GRIND` low zero bits in the
next squeezed word; then `Q` indices in `[0, 2^HEIGHT)` are drawn into the sorted distinct `QA`
(`NQ` of them). -/
def fPowSample : EvmFn :=
  let pad := fun (n : Nat) => mcopy (c (QA + 32 * n)) (c QA) (c (32 * n))
  let jump := fun (n : Nat) =>
    [dupN 2, dupN 2, c (32 * (n - 1)), opAdd, opMload, opLt, c (32 * n), opMul, opAdd]
  let large := eGt (gv vQ) (c 31)
  {
  name := "_pow_sample"
  body := seqList [
    whenDo (eGt (gv vGRIND) (c 0)) (seqList [
      absorbCd "whir/pow" (gv vCUR) (c 8),
      .callFn fnDrawWord,
      require (eIsZero (eAnd (gv vW) (eSub (eShl (c 1) (gv vGRIND)) (c 1)))) "ProofOfWork()",
      inc vCUR 8]),
    -- A sorted query prefix followed by 2^32 sentinels. Borrow MI until the
    -- Merkle phase. The 256-word scratch span fits in QA ++ MI.
    -- For Q ≤ 31 only 32 words and five search steps are needed.
    sv vNQ (c 0),
    mstore (c QA) (c (2 ^ 32)),
    seqList ([1, 2, 4, 8, 16].map pad),
    whenDo large (seqList ([32, 64, 128].map pad)),
    forUp vI (c 0) (gv vQ) (seqList [
      .callFn fnDrawWord,
      -- Stack key, ptr. Jump past each candidate prefix strictly below
      -- key. Each jump inspects its last word. This computes lower_bound
      -- even for duplicates and leaves the first sentinel when appending.
      eAnd (gv vW) (eSub (eShl (c 1) (gv vHEIGHT)) (c 1)), c QA,
      whenDo large (seqList ([128, 64, 32].flatMap jump)),
      seqList ([16, 8, 4, 2, 1].flatMap jump),
      dupN 2, dupN 2, opMload, opEq,
      .ifNz (seqList [popS, popS]) (seqList [
        -- Overlapping MCOPY shifts [ptr, QA + 32*NQ) right one word.
        wAt QA (gv vNQ), dupN 2, swapN 1, opSub, dupN 2, dupN 1, c 32, opAdd, op 0x5e,
        opMstore, inc vNQ])])]
  }

/-! ## 7. Merkle multi-openings -/

def fnMerkle : Nat := 9
def fnLoadLeaf : Nat := 21

/-- `fn 9`: the root of the level `MI[0..NQ), MD[0..NQ)` (node indices `2^HEIGHT + q`, leaf
digests) with siblings read in order from `calldata[SIB ..]`; exactly `NSIB` must be used. The
next level is written over the current one (its `k`-th node lands at an index `<= k`); a node
whose sibling is the next opened node pairs with it, otherwise it takes the next sibling from
calldata, on its left when the node is odd. Checks the root against `ROOT`. Stack: `sib cnt` per
level, `sib cnt out k` inside one (byte offsets). -/
def fMerkle : EvmFn := {
  name := "_merkle"
  body := seqList [
    gv vSIB, eShl (gv vNQ) (c 5),
    whileDo (seqList [pushNat 1, pushNat MI, opMload, opGt]) (seqList [
      -- End sentinel. Every live node is at least 2, so its sibling
      -- is nonzero. No separate bounds branch for the last node.
      c 0, dupN 2, c MI, opAdd, opMstore,
      pushNat 0, pushNat 0,
      whileDo (seqList [dupN 3, dupN 2, opLt]) (seqList [
        -- node
        dupN 1, pushNat MI, opAdd, opMload,
        -- pair := MI[k + 32] == node ^ 1
        dupN 2, pushNat (MI + 32), opAdd, opMload, dupN 2, pushNat 1, opXor, opEq,
        .ifNz
          (seqList [
            c 64, dupN 3, c MD, opAdd, c NODE, op 0x5e,
            swapN 1, pushNat 64, opAdd, swapN 1])
          (seqList [
            dupN 5, opCdLoad, swapN 5, pushNat 32, opAdd, swapN 5,
            dupN 3, pushNat MD, opAdd, opMload,
            dupN 3, pushNat 1, opAnd,
            .ifNz
              (seqList [pushNat (NODE + 32), opMstore, pushNat NODE, opMstore])
              (seqList [pushNat NODE, opMstore, pushNat (NODE + 32), opMstore]),
            swapN 1, pushNat 32, opAdd, swapN 1]),
        -- MI[out] = node >> 1, MD[out] = keccak(left || right), out += 32
        pushNat 1, opShr, dupN 3, pushNat MI, opAdd, opMstore,
        pushNat 64, pushNat NODE, opKeccak, dupN 3, pushNat MD, opAdd, opMstore,
        swapN 1, pushNat 32, opAdd, swapN 1]),
      popS, swapN 1, popS]),
    popS,
    eAdd (gv vSIB) (eShl (gv vNSIB) (c 5)), opEq, opIsZero,
    .ifNz (revertErr "MerkleSiblings()") .skip,
    require (eEq (eMload (c MD)) (gv vROOT)) "MerkleRoot()"]
}

def repeat64 (n : Nat) : Nat := n * ((2^256-1) / (2^64-1))

/-- `fn 21`: `calldata[SRC .. SRC + LBV)` (8-byte big-endian limbs, `LBV` a multiple of 32) into the
words at `DST`, every limb canonical. Four limbs per `CALLDATALOAD`. Stack: `bad end dst src`. -/
def fLoadLeaf : EvmFn := {
  name := "_load_leaf"
  body := seqList ([
    c 0, eAdd (gv vSRC) (gv vLBV), gv vDST, gv vSRC,
    whileDo (seqList [dupN 3, dupN 2, opLt]) (seqList (
      -- Test four limbs simultaneously. If any high bit was set the
      -- original word already fails. Otherwise adding 2^63-p in each
      -- lane cannot carry and sets bit 63 exactly for limbs >= p.
      [dupN 1, opCdLoad, dupN 1, c (repeat64 (2^63-P)), opAdd, dupN 2,
       opOr, dupN 6, opOr, swapN 5, popS] ++
      ([(192, 0), (128, 1), (64, 2), (0, 3)].flatMap fun (sh, i) =>
        [dupN 1] ++ (if sh = 0 then [] else [pushNat sh, opShr]) ++
        (if sh = 192 then [] else [pushNat mask64, opAnd]) ++
        [dupN 4, pushNat (32 * i), opAdd, opMstore]) ++
      [popS, pushNat 32, opAdd, swapN 1, pushNat 128, opAdd, swapN 1]))] ++
    [popS, popS, popS, c (repeat64 (2^63)), opAnd, .ifNz (revertErr "NonCanonical()") .skip])
}

/-! ## 8. Folding a fiber -/

def fnPrepared : Nat := 10
def fnFoldExt2 : Nat := 13
def fnFoldExt3 : Nat := 22

/-- In the later rounds, `rᵢ` is the same extension multiplier for every
query at the same level. Store its multiplication matrix by columns,
packing two coefficients per EVM word. X^5 = X + 5, hence
V = (a0+a4, a3+5a4, a2+5a3, a1+5a2). Column j is X^j · A. -/
def prepareFold : EvmStmt :=
  let a (j : Nat) := ld (EA + j*32)
  let v (j : Nat) := ld (EC + j*32)
  let five (j : Nat) := eMul (a j) (c 5)
  let col (a0 a1 a2 a3 a4 : EvmStmt) :=
    [eOr a0 (eShl a1 (c 128)), eOr a2 (eShl a3 (c 128)), a4]
  let packed :=
    col (a 0) (a 1) (a 2) (a 3) (a 4) ++
    col (five 4) (v 0) (a 1) (a 2) (a 3) ++
    col (five 3) (v 1) (v 0) (a 1) (a 2) ++
    col (five 2) (v 2) (v 1) (v 0) (a 1) ++
    col (five 1) (v 3) (v 2) (v 1) (v 0)
  seqList [
    sv vU (c TPK),
    forUp vS (c 0) (gv vK) (seqList [
      xCopy (c EA) (eAdd (gv vRPTR) (eMul (gv vS) (c 160))),
      st EC (eAdd (a 0) (a 4)),
      st (EC+32) (eAdd (a 3) (five 4)),
      st (EC+64) (eAdd (a 2) (five 3)),
      st (EC+96) (eAdd (a 1) (five 2)),
      seqList (packed.zipIdx.map fun (value,j) => mstore (addrOff (gv vU) (32*j)) value),
      inc vU 480])]

/-- Apply a fixed multiplication matrix to EB. Each output limb is below
2^128 by extMul_no_overflow. The EC summands can remain unreduced until
the packed dot products have been unpacked. -/
def preparedProduct (level : Nat) : EvmFn :=
  let mat := TPK + 480 * level
  let product := fun (j k extra : Nat) =>
    [dupN (5-j+extra), ld (mat+96*j+32*k), opMul]
  let dot := fun (k : Nat) =>
    product 0 k 0 ++ (List.range 4).flatMap (fun j => product (j+1) k 1 ++ [opAdd])
  let unpack := fun (d : Nat) =>
    [dupN 1, c M128, opAnd] ++ reduceStore d ++ [c 128, opShr] ++ reduceStore (d+32)
  { name := "_prepared" ++ toString level
    body := seqList (((List.range 5).map fun i => ld (EB + 32*i)) ++
      dot 0 ++ unpack EC ++ dot 1 ++ unpack (EC+64) ++ dot 2 ++ reduceStore (EC+128) ++
      List.replicate 5 popS) }

/-- A later round's fold of the `Ext5` fiber `FB[0..2^K)`, unrolled for one `K`: each level
computes, for its pairs `(a, b)` with twiddle `w = x_0^-(2^i) zeta^-(j 2^i)` (`WT`, from `ZT` and
squared from level to level), `U[a] := U[a] + U[b] + r_i ((U[a] - U[b]) w)` (the `fold_fiber`
level times two, sums unreduced below `2^(K+1) p`, the product through the level's
prepared matrix), and `VV := 2^-K U[0]`. Stack: `P KP`. -/
def foldExtBody (K : Nat) : List EvmStmt :=
  let n := 2 ^ K
  let wgen := [pP, pushNat KP, gv vXINV] ++ (List.range (n / 2)).flatMap (fun j =>
      [dupN 3, dupN 2, pushNat (ZT + 32 * j), opMload, opMulMod, pushNat (WT + 32 * j), opMstore]) ++ [popS]
  let levels := (List.range K).flatMap fun i =>
    let half := n / 2 ^ (i + 1)
    -- only `U[0 .. 2 half)` is live at this level
    let nodes := (List.range half).flatMap fun j =>
      let a := FB + 160 * j
      let b := a + 160 * half
      ((List.range 5).flatMap fun l =>
        [pushNat (a + 32 * l), opMload, pushNat (b + 32 * l), opMload,
         dupN 2, dupN 2, opAdd, pushNat (a + 32 * l), opMstore,
         swapN 1, dupN 3, opAdd, opSub,
         dupN 3, swapN 1, pushNat (WT + 32 * j), opMload, opMulMod,
         pushNat (EB + 32 * l), opMstore]) ++
      [.callFn (fnPrepared+i)] ++
      ((List.range 5).flatMap fun l =>
        [pushNat (a + 32 * l), opMload, pushNat (EC + 32 * l), opMload, opAdd, pushNat (a + 32 * l), opMstore])
    let sq := if i + 1 < K then (List.range (half / 2)).flatMap fun j =>
        [dupN 2, pushNat (WT + 32 * j), opMload, dupN 1, opMulMod, pushNat (WT + 32 * j), opMstore]
      else []
    nodes ++ sq
  wgen ++ levels ++ [popS, popS] ++
    (List.range 5).map fun l => st (VV + 32 * l) (mulMod (ld (FB + 32 * l)) (gv vINV2K))

def fFoldExt2 : EvmFn := { name := "_fold_ext2", body := seqList (foldExtBody 2) }
def fFoldExt3 : EvmFn := { name := "_fold_ext3", body := seqList (foldExtBody 3) }

/-! ## 9. The final polynomial -/

def fnHornerBase : Nat := 14
def fnHornerExt : Nat := 15
def fnMleTail : Nat := 16

/-- The packed-lane accumulators `accC accB accA` (with `accA` on top and a multiplier `m` at
depth 5, a row pointer at depth 4) gain `A m`, `B m`, `C m` for the row `(A, B, C)`; each lane is
a sum of products below `2^122`, at most 64 of them, so it stays below `2^128` and never carries
into its neighbour. -/
def packedMac : List EvmStmt :=
  [dupN 4, opMload, dupN 6, opMul, opAdd, swapN 1,
   dupN 4, pushNat 32, opAdd, opMload, dupN 6, opMul, opAdd, swapN 2,
   dupN 4, pushNat 64, opAdd, opMload, dupN 6, opMul, opAdd, swapN 2, swapN 1]

/-- Reduce the packed accumulators `accC accB accA` (top) into the five limbs at `dst`. -/
def packedOut (dst : Nat) : List EvmStmt :=
  [dupN 1, pushNat M128, opAnd, pP, swapN 1, opMod, pushNat dst, opMstore,
   pushNat 128, opShr, pP, swapN 1, opMod, pushNat (dst + 32), opMstore,
   dupN 1, pushNat M128, opAnd, pP, swapN 1, opMod, pushNat (dst + 64), opMstore,
   pushNat 128, opShr, pP, swapN 1, opMod, pushNat (dst + 96), opMstore,
   pP, swapN 1, opMod, pushNat (dst + 128), opMstore]

/-- Pack the `Ext5` at `a` into the three words at `d`. -/
def packExt (d a : EvmStmt) : EvmStmt :=
  seqList [
    mstore d (eOr (xld a 0) (eShl (xld a 1) (c 128))),
    mstore (addrOff d 32) (eOr (xld a 2) (eShl (xld a 3) (c 128))),
    mstore (addrOff d 64) (xld a 4)]

/-- `fn 14`: evaluate packed coefficients between `U` and `T` (exclusive) at `Y`,
writing `PV` and replacing `Y` by its power at the end. One `MULMOD` for the power
and three `MUL`s per coefficient, reduced once. Stack:
`end Y pw ptr accC accB accA`. -/
def fHornerBase : EvmFn := {
  name := "_poly_base"
  body := seqList ([
    gv vT, gv vY, c 1, gv vU, c 0, c 0, c 0,
    whileDo (seqList [dupN 7, dupN 5, opLt]) (seqList (
      -- two coefficients per pass (`FDIM` rounded up to even): pw := pw Y, ptr += 96 after each
      (List.replicate 2 (packedMac ++
        [pP, dupN 7, dupN 7, opMulMod, swapN 5, popS,
         swapN 3, pushNat 96, opAdd, swapN 3])).flatten))] ++
    packedOut PV ++ [popS, c (V vY), opMstore, popS, popS])
}

def finalAtBase : EvmStmt := seqList [
  sv vU (c FPK),
  sv vT (eAdd (c FPK) (eMul (eShl (eShr (eAdd (gv vFDIM) (c 1)) (c 1)) (c 1)) (c 96))),
  .callFn fnHornerBase]

/-- `fn 15`: `PV := sum_t FINAL[t] HP^t`. -/
def fHornerExt : EvmFn := {
  name := "_horner_ext"
  body := seqList [
    sv vT (xAt FINAL (eSub (gv vFDIM) (c 1))),
    xCopy (c PV) (gv vT),
    whileDo (eGt (gv vT) (c FINAL)) (seqList [
      sv vT (eSub (gv vT) (c 160)),
      xMul (c PV) (c PV) (c HP),
      xAdd (c PV) (c PV) (gv vT)])]
}

/-- `fn 16`: `PV :=` the multilinear polynomial with coefficients `FINAL` (`FDIM` of them, zero
beyond) at the last `FV` coordinates of the claim point `(z, 0, ...)` (`z` at `calldata[TMP2 ..]`),
folding a copy in `FB` as `mle_eval_coeffs` does: pairs combine, an odd last entry carries over. -/
def fMleTail : EvmFn := {
  name := "_mle_tail"
  body := seqList [
    mcopy (c FB) (c FINAL) (eMul (gv vFDIM) (c 160)),
    sv vFLEN (gv vFDIM),
    forUp vJ (c 0) (gv vFV) (whenDo (eGt (gv vFLEN) (c 1)) (seqList [
      -- coordinate `M - FV + j` of `(z, 0)`: zero past the claim's `N` coordinates
      sv vE (eAdd (eSub (gv vM) (gv vFV)) (gv vJ)),
      ifThenElse (eLt (gv vE) (gv vN))
        (loadExt (c HP) (eAdd (gv vTMP2) (eMul (gv vE) (c 40))))
        (xZero (c HP)),
      sv vHALF (eShr (gv vFLEN) (c 1)),
      forUp vS (c 0) (gv vHALF) (seqList [
        xMul (c T1) (c HP) (xAt FB (eAdd (eShl (gv vS) (c 1)) (c 1))),
        xAdd (xAt FB (gv vS)) (xAt FB (eShl (gv vS) (c 1))) (c T1)]),
      whenDo (eAnd (gv vFLEN) (c 1)) (xCopy (xAt FB (gv vHALF)) (xAt FB (eSub (gv vFLEN) (c 1)))),
      sv vFLEN (eSub (gv vFLEN) (gv vHALF))])),
    xCopy (c PV) (c FB)]
}

/-! ## 10. One constraint term of the final check -/

def fnTerm : Nat := 17

/-- Evaluate a packed polynomial per group of subsequent challenges.
The power of y returned by each evaluation starts the following group. -/
def applyShiftBlocks : EvmStmt := seqList [
  sv vU (eMload (wAt QA (gv vE))),
  whileDo (eLt (gv vU) (eMload (wAt QA (gv vRN)))) (seqList [
    sv vT (eMload (gv vU)), inc vU 32, .callFn fnHornerBase,
    xMul (c ACC) (c ACC) (c PV), sv vU (gv vT)])]

/-- `fn 17`: `SUM += coef eq(head, r[offset..]) P(tail)` (the product started at `coef`) for the
term at `TPTR`
(`kind 0`: a claim, point `z` at calldata `point`; `kind 1`: `pow(w)` with `w = OMS[point]`;
`kind 2`: `pow(y)` with `y = point` in the base field). The eq factor is
`(1 - r_i) + h_i (2 r_i - 1)`. -/
def fTerm : EvmFn := {
  name := "_term"
  body := seqList [
    sv vE (eMload (addrOff (gv vTPTR) 32)),                                     -- offset
    sv vHALF (eSub (eSub (gv vM) (gv vE)) (gv vFV)),                             -- head length
    sv vS (eMload (gv vTPTR)),                                                   -- kind
    sv vTMP2 (eMload (addrOff (gv vTPTR) 224)),                                  -- point
    xCopy (c ACC) (addrOff (gv vTPTR) 64),                                       -- coef
    whenDo (eEq (gv vS) (c 1)) (xCopy (c HP) (xAt OMS (gv vTMP2))),
    whenDo (eEq (gv vS) (c 2)) (sv vY (gv vTMP2)),
    ifThenElse (eEq (gv vS) (c 2))
      applyShiftBlocks
      (forUp vJ (c 0) (gv vHALF) (seqList [
        whenDo (eIsZero (gv vS)) (loadExt (c HP) (eAdd (gv vTMP2) (eMul (gv vJ) (c 40)))),
        xMul (c FF) (c HP) (xAt RB (eAdd (gv vE) (gv vJ))),
        whenDo (eEq (gv vS) (c 1)) (xMul (c HP) (c HP) (c HP)),
        xAdd (c FF) (c FF) (xAt RA (eAdd (gv vE) (gv vJ))),
        xMul (c ACC) (c ACC) (c FF)])),
    ifThenElse (eIsZero (gv vS)) (.callFn fnMleTail)
      (ifThenElse (eEq (gv vS) (c 1)) (.callFn fnHornerExt) finalAtBase),
    xMul (c ACC) (c ACC) (c PV),
    xAdd (c SUM) (c SUM) (c ACC)]
}

/-- Append a term `(kind, offset = RN, COEF, point)`. -/
def pushTerm (kind : Nat) (point : EvmStmt) : EvmStmt :=
  seqList [
    sv vTPTR (eAdd (c TERMS) (eShl (gv vNT) (c 8))),
    mstore (gv vTPTR) (c kind),
    mstore (addrOff (gv vTPTR) 32) (gv vRN),
    xCopy (addrOff (gv vTPTR) 64) (c COEF),
    mstore (addrOff (gv vTPTR) 224) point,
    inc vNT]

/-! ## 10b. Round 0: the fold as a base-field DIF -/

def fnDif4 : Nat := 18
def fnDif5 : Nat := 19
def fnFoldDot : Nat := 20

/-- Round 0's fold of the base fiber `BV[0..2^K)`, unrolled for one `K`. The fold is multilinear
in the round's challenges with base-field coefficients: an in-place decimation-in-frequency pass
whose level-`i` twiddles are `x_0^-(2^i) zeta^-(j 2^i)` (`WT`, squared from level to level) leaves
the coefficient of `prod_{i in m} r_i` (times `2^K`) at position `bitrev_K(m)`. Sums stay unreduced
(below `2^K p`), differences are taken as `a + KP - b` and reduced by the twiddle `MULMOD`.
Stack: `P KP`. -/
def difBody (K : Nat) : List EvmStmt :=
  let n := 2 ^ K
  let wgen := [pP, pushNat KP, gv vXINV] ++ (List.range (n / 2)).flatMap (fun j =>
      [dupN 3, dupN 2, pushNat (ZT + 32 * j), opMload, opMulMod, pushNat (WT + 32 * j), opMstore]) ++ [popS]
  let levels := (List.range K).flatMap fun i =>
    let half := n / 2 ^ (i + 1)
    let bfs := (List.range (n / (2 * half))).flatMap fun blk => (List.range half).flatMap fun j =>
      let a := blk * 2 * half + j
      let b := a + half
      [pushNat (BV + 32 * a), opMload, pushNat (BV + 32 * b), opMload,
       dupN 2, dupN 2, opAdd, pushNat (BV + 32 * a), opMstore,
       swapN 1, dupN 3, opAdd, opSub,
       dupN 3, swapN 1, pushNat (WT + 32 * j), opMload, opMulMod,
       pushNat (BV + 32 * b), opMstore]
    let sq := if i + 1 < K then (List.range (half / 2)).flatMap fun j =>
        [dupN 2, pushNat (WT + 32 * j), opMload, dupN 1, opMulMod, pushNat (WT + 32 * j), opMstore]
      else []
    bfs ++ sq
  wgen ++ levels ++ [popS, popS]

def fDif4 : EvmFn := { name := "_dif4", body := seqList (difBody 4) }
def fDif5 : EvmFn := { name := "_dif5", body := seqList (difBody 5) }

/-- `fn 20`: `VV := sum_p TPK[p] (BV[p] mod p)` on packed lanes. Stack:
`end P ptrV u ptrT accC accB accA`. -/
def fFoldDot : EvmFn := {
  name := "_fold_dot"
  body := seqList ([
    eAdd (c BV) (eShl (gv vWIDTH) (c 5)), pP, c BV, c 0, c TPK, c 0, c 0, c 0,
    whileDo (seqList [dupN 8, dupN 7, opLt]) (seqList ((List.replicate 4 (
      -- Both possible widths are multiples of four.
      -- u := BV[ptrV] mod p
      [dupN 7, dupN 7, opMload, opMod, swapN 5, popS] ++
      packedMac ++
      [swapN 3, pushNat 96, opAdd, swapN 3,
       swapN 5, pushNat 32, opAdd, swapN 5])).flatten))] ++
    packedOut VV ++ [popS, popS, popS, popS, popS])
}

/-! ## 11. One round -/

def fnRound : Nat := 23

/-- Field `f` of round `RI`'s row. -/
def rtField (f : Nat) : EvmStmt := eMload (eAdd (c (RT + 32 * f)) (eShl (gv vRI) (c 8)))

/-- All domains embed into the subgroup of order 2^32.
Each window stores powers 0..15 of its base. Compute 2..15 at runtime
to leave room for the packed kernels. Stack: end base ptr value. -/
def initPowers : EvmStmt :=
  seqList ((List.range 8).map fun i =>
    let pos := POWERS + 512 * i
    seqList [
      st pos (c 1), c (pos+512), c (powMod (gen 32) (16^i) P), c (pos+32), dupN 2,
      whileDo (seqList [dupN 4, dupN 3, opLt]) (seqList [
        dupN 1, dupN 3, opMstore,
        pP, dupN 4, dupN 3, opMulMod, swapN 1, popS,
        swapN 1, c 32, opAdd, swapN 1]),
      popS, popS, popS, popS])

/-- `(gen 32)^idx`. The low 32 bits suffice also for negative exponents
(modulo 2^256). Use all eight nibbles. Scratch: vU. -/
def lookupPower (idx : EvmStmt) : EvmStmt :=
  seqList [sv vU (eShl idx (c 5)),
    (List.range 8).foldl (fun a i =>
      let off := eAnd (eShr (gv vU) (c (4 * i))) (c (15 * 32))
      let v := eMload (eAdd (c (POWERS + 512 * i)) off)
      if i == 0 then v else mulMod a v) (c 1)]

/-- One byte per reversed 5-bit index. A 4-bit reversal is the same byte shifted right once. -/
def bitRev5Table : Nat :=
  (List.range 32).foldl (fun t i =>
    let rev := (List.range 5).foldl (fun r j => 2 * r + i / 2 ^ j % 2) 0
    t + rev * 256 ^ i) 0

/-- After the last Merkle opening the round-0 tensor and twiddle buffers
are dead. For each subsequent round, store the polynomial
  ∏ᵢ ((1-rᵢ) + (2rᵢ-1) Y^(2^i))
as a pointer to the next block followed by its 4 or 8 packed coefficients.
All shift terms starting at that round (or earlier) reuse this block.
For each coefficient p, the low child is p-pr and the high child is
pr-(p-pr). This uses one extension multiplication per internal node.
QA[offset] points to the block for that round. QA[RN] points past the end.
In `WhirTerminalSplit.lean`, `block_eval_prod` proves that a model of this expansion has the value of the
polynomial. A `#guard` there runs this code in a probe on fixed inputs and compares the sums over the terms
with the models, not the blocks themselves. -/
def shiftBlocks : EvmStmt := seqList [
  sv vRI (c 0), sv vE (rtField 0), sv vS (c TPK),
  forUp vRI (c 1) (gv vNR) (seqList [
    mstore (wAt QA (gv vE)) (gv vS),
    xOne (c FB), sv vHALF (c 1),
    forUp vI (c 0) (rtField 0) (seqList [
      xCopy (c EA) (xAt RALL (gv vE)),
      sv vU (c FB), sv vT (xAt FB (gv vHALF)),
      forUp vJ (c 0) (gv vHALF) (seqList [
        xCopy (c EB) (gv vU), .callFn fnExtMul,
        xSub (gv vU) (c EB) (c EC),
        xSub (gv vT) (c EC) (gv vU),
        inc vU 160, inc vT 160]),
      inc vE, sv vHALF (eShl (gv vHALF) (c 1))]),
    sv vT (gv vS), inc vS 32, sv vU (c FB),
    forUp vI (c 0) (gv vHALF) (seqList [
      packExt (gv vS) (gv vU), inc vS 96, inc vU 160]),
    mstore (gv vT) (gv vS)]),
  mstore (wAt QA (gv vRN)) (gv vS)]

/-- The final polynomial at `CUR`: its elements at `FINAL`, its packed rows at `FPK`. -/
def loadFinal : EvmStmt := seqList [
  forUp vI (c 0) (gv vFDIM) (seqList [
    loadExt (xAt FINAL (gv vI)) (eAdd (gv vCUR) (eMul (gv vI) (c 40))),
    packExt (eAdd (c FPK) (eMul (gv vI) (c 96))) (xAt FINAL (gv vI))]),
  -- an odd final dimension gets a zero row, so the evaluation can take two rows a pass
  whenDo (eAnd (gv vFDIM) (c 1)) (seqList [
    sv vU (eAdd (c FPK) (eMul (gv vFDIM) (c 96))),
    mstore (gv vU) (c 0), mstore (addrOff (gv vU) 32) (c 0), mstore (addrOff (gv vU) 64) (c 0)])]

/-- `fn 23`: round `RI`: its sumcheck, next root and out-of-domain answers (or the final
polynomial), proof of work and queries, the Merkle multi-opening, every fiber's fold, and the
constraints the round adds (or, in the last round, the fold-against-final-polynomial checks). -/
def fRound : EvmFn := {
  name := "_round"
  body := seqList [
    sv vK (rtField 0), sv vLD (rtField 1), sv vQ (rtField 2), sv vOODN (rtField 3),
    sv vHEIGHT (eSub (gv vLD) (gv vK)), sv vWIDTH (eShl (c 1) (gv vK)),
    sv vRPTR (xAt RALL (gv vRN)),
    forUp vI (c 0) (gv vK) (.callFn fnSumcheck),
    -- zero knowledge, round 0: the mask claim `mu`, then `beta`, and `SIGMA += beta mu`
    whenDo (eAnd (eIsZero (gv vRI)) (gv vZK)) (seqList [
      absorbCd "whir/mask" (gv vCUR) (c 40),
      loadExt (c T1) (gv vCUR),
      drawExt (c BETA),
      xMul (c T1) (c BETA) (c T1), xAdd (c SIGMA) (c SIGMA) (c T1),
      inc vCUR 40]),
    ifThenElse (eLt (eAdd (gv vRI) (c 1)) (gv vNR))
      (seqList [
        sv vNEXTROOT (eCalldataLoad (gv vCUR)),
        absorbCd "whir/root" (gv vCUR) (c 32), inc vCUR 32,
        forUp vI (c 0) (gv vOODN) (drawExt (xAt OMS (eAdd (gv vNOMS) (gv vI)))),
        absorbCd "whir/ood" (gv vCUR) (eMul (gv vOODN) (c 40)),
        sv vNOODP (gv vCUR), sv vCUR (eAdd (gv vCUR) (eMul (gv vOODN) (c 40)))])
      (seqList [
        absorbCd "whir/final" (gv vCUR) (eMul (gv vFDIM) (c 40)),
        loadFinal,
        sv vCUR (eAdd (gv vCUR) (eMul (gv vFDIM) (c 40)))]),
    .callFn fnPowSample,
    require (eEq (eShr (eCalldataLoad (gv vCUR)) (c 240)) (gv vNQ)) "QueryCount()",
    sv vNSIB (eAnd (eShr (eCalldataLoad (gv vCUR)) (c 224)) (c 0xffff)),
    inc vCUR 4,
    -- a round-0 leaf is `[salt] || values || [mask value]`, hashed after `[tree_nonce]`
    sv vLBV (eShl (gv vWIDTH) (c 3)),
    whenDo (eGt (gv vRI) (c 0)) (sv vLBV (eMul (gv vWIDTH) (c 40))),
    sv vZH (ifThenElse (eIsZero (gv vRI)) (gv vZOFF) (c 0)),
    sv vLB (eAdd (gv vLBV) (eMul (eShr (gv vZH) (c 5)) (c 72))),
    sv vLEAVES (gv vCUR), sv vCUR (eAdd (gv vCUR) (eMul (gv vNQ) (gv vLB))),
    sv vSIB (gv vCUR), sv vCUR (eAdd (gv vCUR) (eShl (gv vNSIB) (c 5))),
    sv vZINV0 (rtField 4), sv vINV2K (rtField 5),
    -- round 0: `R(m) = prod_{i in m} r_i` in `FB`, then `TPK[bitrev m] = 2^-K R(m)`, and `zeta^-j`
    whenDo (eIsZero (gv vRI)) (seqList [
      xOne (c FB),
      forUp vI (c 0) (gv vK) (seqList [
        sv vS (eShl (c 1) (gv vI)),
        forUp vJ (c 0) (gv vS)
          (xMul (xAt FB (eAdd (gv vJ) (gv vS))) (xAt FB (gv vJ)) (eAdd (gv vRPTR) (eMul (gv vI) (c 160))))]),
      forUp vJ (c 0) (gv vWIDTH) (seqList [
        sv vU (eShr (eAnd (eShr (c bitRev5Table) (eShl (gv vJ) (c 3))) (c 31)) (eSub (c 5) (gv vK))),
        xMulB (c T1) (xAt FB (gv vJ)) (gv vINV2K),
        packExt (eAdd (c TPK) (eMul (gv vU) (c 96))) (c T1)]),
    ]),
    st ZT (c 1),
    forUp vI (c 1) (eShr (gv vWIDTH) (c 1))
      (mstore (wAt ZT (gv vI)) (mulMod (eMload (wAt ZT (eSub (gv vI) (c 1)))) (gv vZINV0))),
    -- the leaves and the multi-opening
    forUp vI (c 0) (gv vNQ) (seqList [
      mstore (wAt MI (gv vI)) (eAdd (eShl (c 1) (gv vHEIGHT)) (eMload (wAt QA (gv vI)))),
      st LEAF (gv vNONCE),
      calldataCopy (eAdd (c LEAF) (gv vZH)) (eAdd (gv vLEAVES) (eMul (gv vI) (gv vLB))) (gv vLB),
      mstore (wAt MD (gv vI)) (eKeccakMem (c LEAF) (eAdd (gv vLB) (gv vZH)))]),
    .callFn fnMerkle,
    -- the constraints this round adds start with its out-of-domain answers
    whenDo (eLt (eAdd (gv vRI) (c 1)) (gv vNR)) (seqList [
      drawExt (c GAMMA), xCopy (c COEF) (c GAMMA),
      forUp vI (c 0) (gv vOODN) (seqList [
        loadExt (c T1) (eAdd (gv vNOODP) (eMul (gv vI) (c 40))),
        xMul (c T1) (c T1) (c COEF), xAdd (c SIGMA) (c SIGMA) (c T1),
        pushTerm 1 (eAdd (gv vNOMS) (gv vI)),
        xMul (c COEF) (c COEF) (c GAMMA)]),
      sv vNOMS (eAdd (gv vNOMS) (gv vOODN))]),
    whenDo (eGt (gv vRI) (c 0)) prepareFold,
    -- every fiber
    forUp vJ (c 0) (gv vNQ) (seqList [
      -- x_0^-1 = w^-q and y = w^(2^K q) in the common order-2^32 group.
      sv vE (eMload (wAt QA (gv vJ))),
      sv vXINV (lookupPower (eShl (eSub (c 0) (gv vE)) (eSub (c 32) (gv vLD)))),
      sv vY (lookupPower (eShl (gv vE) (eSub (c 32) (gv vHEIGHT)))),
      sv vSRC (eAdd (eAdd (gv vLEAVES) (eMul (gv vJ) (gv vLB))) (gv vZH)),
      sv vDST (ifThenElse (eIsZero (gv vRI)) (c BV) (c FB)),
      .callFn fnLoadLeaf,
      ifThenElse (eIsZero (gv vRI))
        (seqList [ifThenElse (eEq (gv vK) (c 4)) (.callFn fnDif4) (.callFn fnDif5), .callFn fnFoldDot])
        (ifThenElse (eEq (gv vK) (c 3)) (.callFn fnFoldExt3) (.callFn fnFoldExt2)),
      -- zero knowledge, round 0: the shift value is `Fold + beta R(y)`
      whenDo (eGt (gv vZH) (c 0)) (seqList [
        loadExt (c T1) (eSub (eAdd (gv vLEAVES) (eMul (eAdd (gv vJ) (c 1)) (gv vLB))) (c 40)),
        xMul (c T1) (c BETA) (c T1), xAdd (c VV) (c VV) (c T1)]),
      ifThenElse (eLt (eAdd (gv vRI) (c 1)) (gv vNR))
        (seqList [
          xMul (c T1) (c VV) (c COEF), xAdd (c SIGMA) (c SIGMA) (c T1),
          pushTerm 2 (gv vY),
          xMul (c COEF) (c COEF) (c GAMMA)])
        (seqList [
          finalAtBase,
          require (xEq (c VV) (c PV)) "FinalFold()"])]),
    sv vROOT (gv vNEXTROOT)]
}

/-! ## 12. Verification -/

def fnVerify : Nat := 24

/-- The words of a byte string, zero-padded on the right. -/
def bytesWords (bs : List UInt8) : List Nat :=
  (List.range ((bs.length + 31) / 32)).map fun i =>
    let ch := (bs.drop (32 * i)).take 32
    bytesToNatBE (ch ++ List.replicate (32 - ch.length) 0)

/-- Round row `r` of profile `p`: `(fold, logDomain, queries, oodNext, zeta^-1, 2^-fold)`. -/
def roundRow (k ld q oodn : Nat) : List Nat := [k, ld, q, oodn, invP (gen k), powMod INV2 k P]

/-- Load profile `p` (number `pid`) when `VK` is its digest. -/
def selectProfile (pid : Nat) (p : Kat.Profile) : EvmStmt :=
  whenDo (eEq (gv vVK) (pushNat (vkOf p))) (seqList ([
    sv vPID (c pid), sv vN (c p.numVars), sv vM (c p.vars), sv vZK (c (if p.zk then 1 else 0)),
    sv vFV (c p.finalVars), sv vFDIM (c p.finalDim),
    sv vOOD0 (c p.ood0), sv vNR (c p.rounds.length), sv vGRIND (c p.grind)] ++
    (p.rounds.zipIdx.flatMap fun ((k, ld, q, oodn), r) =>
      (roundRow k ld q oodn).zipIdx.map fun (w, f) => st (RT + 256 * r + 32 * f) (pushNat w))))

/-- Write profile `pid`'s descriptor at `TB + 64` and its length to `LEN`. -/
def writeDescriptor (pid : Nat) (p : Kat.Profile) : EvmStmt :=
  let d := descriptor p
  whenDo (eEq (gv vPID) (c pid)) (seqList (
    ((bytesWords d).zipIdx.map fun (w, i) => st (TB + 64 + 32 * i) (pushNat w)) ++ [sv vLEN (c d.length)]))

/-- `1 - r_i` and `2 r_i - 1`, the shared blocks, and the sum over the terms at `SUM`. -/
def sumTerms : EvmStmt := seqList [
  xOne (c T1),
  forUp vI (c 0) (gv vRN) (seqList [
    xSub (xAt RA (gv vI)) (c T1) (xAt RALL (gv vI)),
    xAdd (c T2) (xAt RALL (gv vI)) (xAt RALL (gv vI)),
    xSub (xAt RB (gv vI)) (c T2) (c T1)]),
  shiftBlocks,
  xZero (c SUM),
  forUp vMK (c 0) (gv vNT) (seqList [
    sv vTPTR (eAdd (c TERMS) (eShl (gv vMK) (c 8))),
    .callFn fnTerm])]

/-- `fn 24`: verify the opening at `calldata[P0 .. PEND)` under the schedule `VK` selects, with the
transcript bound to `CTX`. Returns normally or reverts. -/
def fVerify (ps : List Kat.Profile) : EvmFn := {
  name := "_verify"
  body := seqList ([
    sv vPID (c 0)] ++
    (ps.zipIdx.map fun (p, i) => selectProfile (i + 1) p) ++ [
    require (eGt (gv vPID) (c 0)) "UnknownVerifyingKey()",
    st TB (pushNat chanH0), sv vUSED (c 4),
    st (TB + 64) (gv vCTX), absorbBuf "dreggfi/statements" (c 32)] ++
    (ps.zipIdx.map fun (p, i) => writeDescriptor (i + 1) p) ++ [
    absorbBuf "whir/params" (gv vLEN),
    -- the commitment `root || 0x00`, or `root || 0x01 || tree_nonce` with zero knowledge
    sv vZOFF (eShl (gv vZK) (c 5)),
    sv vROOT (eCalldataLoad (gv vP0)),
    sv vNONCE (eCalldataLoad (eAdd (gv vP0) (c 32))),
    st (TB + 64) (gv vROOT), st (TB + 97) (gv vNONCE), mstore8 (c (TB + 96)) (gv vZK),
    absorbBuf "whir/commitment" (eAdd (c 33) (gv vZOFF)),
    -- the claims
    sv vP0 (eAdd (gv vP0) (gv vZOFF)),
    sv vNCL (eShr (eCalldataLoad (eAdd (gv vP0) (c 32))) (c 224)),
    require (eAnd (eGt (gv vNCL) (c 0)) (eLe (gv vNCL) (c 8))) "Claims()",
    st (TB + 64) (eShl (gv vNCL) (c 192)),
    absorbBuf "whir/claims" (c 8),
    sv vLEAVES (eMul (eAdd (gv vN) (c 1)) (c 40)),
    forUp vI (c 0) (gv vNCL) (seqList [
      sv vTMP2 (eAdd (eAdd (gv vP0) (c 36)) (eMul (gv vI) (gv vLEAVES))),
      absorbCd "whir/claim-point" (gv vTMP2) (eMul (gv vN) (c 40)),
      absorbCd "whir/claim-value" (eAdd (gv vTMP2) (eMul (gv vN) (c 40))) (c 40)]),
    sv vCUR (eAdd (eAdd (gv vP0) (c 36)) (eMul (gv vNCL) (gv vLEAVES))),
    -- the committed oracle's out-of-domain samples, then the claims' combination
    forUp vI (c 0) (gv vOOD0) (drawExt (xAt OMS (gv vI))),
    absorbCd "whir/ood" (gv vCUR) (eMul (gv vOOD0) (c 40)),
    drawExt (c GAMMA),
    xZero (c SIGMA), xOne (c COEF), sv vNT (c 0), sv vRN (c 0),
    forUp vI (c 0) (gv vNCL) (seqList [
      sv vTMP2 (eAdd (eAdd (gv vP0) (c 36)) (eMul (gv vI) (gv vLEAVES))),
      loadExt (c T1) (eAdd (gv vTMP2) (eMul (gv vN) (c 40))),
      xMul (c T1) (c T1) (c COEF), xAdd (c SIGMA) (c SIGMA) (c T1),
      pushTerm 0 (gv vTMP2),
      xMul (c COEF) (c COEF) (c GAMMA)]),
    forUp vI (c 0) (gv vOOD0) (seqList [
      loadExt (c T1) (eAdd (gv vCUR) (eMul (gv vI) (c 40))),
      xMul (c T1) (c T1) (c COEF), xAdd (c SIGMA) (c SIGMA) (c T1),
      pushTerm 1 (gv vI),
      xMul (c COEF) (c COEF) (c GAMMA)]),
    sv vNOMS (gv vOOD0),
    sv vCUR (eAdd (gv vCUR) (eMul (gv vOOD0) (c 40))),
    -- the rounds
    initPowers,
    forUp vRI (c 0) (gv vNR) (.callFn fnRound),
    require (eEq (gv vCUR) (gv vPEND)) "ProofLength()",
    -- every constraint against the running claim
    sumTerms,
    require (xEq (c SUM) (c SIGMA)) "FinalClaim()"])
}

/-! ## 13. Entry points -/

/-- `verifyReceipt` / `verifyWhirOpening` arguments: `(bytes32 vk, bytes32 ctx, bytes proof)` with
`proof` at the canonical offset `0x60`. -/
def decodeArgs : EvmStmt :=
  seqList [
    requireCalldataMin 132,
    sv vVK (eCalldataLoad (c 4)), sv vCTX (eCalldataLoad (c 36)),
    require (eEq (eCalldataLoad (c 68)) (c 96)) "InvalidTerms()",
    sv vP0 (c 132),
    sv vPEND (eCalldataLoad (c 100)),
    require (eLt (gv vPEND) (c (2 ^ 24))) "InvalidTerms()",
    sv vPEND (eAdd (gv vPEND) (c 132)),
    require (eLe (gv vPEND) eCalldataSize) "InvalidTerms()"]

/-- `keccak256(root || nclaims || claims)` of the verified opening. -/
def openingDigest : EvmStmt :=
  seqList [
    sv vTMP (eAdd (eAdd (c 36) (gv vZOFF)) (eMul (gv vNCL) (eMul (eAdd (gv vN) (c 1)) (c 40)))),
    sv vP0 (eSub (gv vP0) (gv vZOFF)),
    calldataCopy (c FB) (gv vP0) (gv vTMP),
    eKeccakMem (c FB) (gv vTMP)]

/-- The verifier for the schedules `ps` (one contract holds as many as fit EIP-170). -/
def whirKeccakProgFor (ps : List Kat.Profile) : EvmProg := {
  fns := #[fExtMul, fDrawWord, fDrawFp, fDrawExt, fAbsorbCd, fAbsorbBuf, fLoadExt, fSumcheck,
    fPowSample, fMerkle, preparedProduct 0, preparedProduct 1, preparedProduct 2,
    fFoldExt2, fHornerBase, fHornerExt, fMleTail, fTerm, fDif4, fDif5, fFoldDot, fLoadLeaf,
    fFoldExt3, fRound, fVerify ps]
  main := selectorDispatch [
    ("verifyReceipt(bytes32,bytes32,bytes)",
      seqList [decodeArgs, .callFn fnVerify, returnWords [c 1]]),
    ("verifyWhirOpening(bytes32,bytes32,bytes)",
      seqList [decodeArgs, .callFn fnVerify, returnWords [openingDigest]])
  ] (revertErr "InvalidTerms()")
}

/-- The `2^16`-variable `Johnson106` / `Johnson128` schedules, transparent and zero-knowledge. -/
def deployedNames : List String :=
  ["n16_johnson106", "n16_johnson128", "n16_johnson106_zk", "n16_johnson128_zk"]

/-- `WhirKeccakVerifier`: the deployed schedules. -/
def whirKeccakProg : EvmProg := whirKeccakProgFor (Kat.profiles.filter (deployedNames.contains ·.name))

/-- `WhirKeccakVerifierWide`: the comparison schedules (`Unique80`, `Qrom128`, `2^20` variables). -/
def whirKeccakWideProg : EvmProg := whirKeccakProgFor (Kat.profiles.filter (!deployedNames.contains ·.name))

#guard match whirKeccakProg.compile with | .ok code => code.size ≤ maxCodeSize | .error _ => false
#guard match whirKeccakWideProg.compile with | .ok code => code.size ≤ maxCodeSize | .error _ => false


/-! ## 14. Known answers -/

/-- Every schedule fits the memory map: rounds, queries, fold widths, final polynomial,
out-of-domain points, challenges, descriptor. -/
def profileFits (p : Kat.Profile) : Bool :=
  p.rounds.length ≤ 8 &&
  TPK + (p.rounds.drop 1).foldl (fun n (k,_,_,_) => n + 32 + 96 * 2^k) 0 ≤ QA &&
  1 ≤ p.finalDim && p.finalVars ≥ 1 && p.finalDim ≤ maxFinal && 40 * p.finalDim ≤ TBEND - TB - 64 &&
  p.vars - p.finalVars ≤ p.numVars && p.vars ≥ p.numVars &&
  40 * p.numVars ≤ TBEND - TB - 64 && (descriptor p).length ≤ TBEND - TB - 64 &&
  p.ood0 + (p.rounds.map fun (_, _, _, o) => o).foldl (· + ·) 0 ≤ maxOod &&
  p.numVars ≤ 32 && (p.rounds.map fun (k, _, _, _) => k).foldl (· + ·) 0 ≤ maxChal &&
  p.rounds.zipIdx.all fun ((k, ld, q, _), r) =>
    q ≤ maxQueries && k < ld && ld ≤ 32 &&
    (if r = 0 then k = 4 || k = 5 else k = 2 || k = 3) &&
    (if r = 0 then 8 * 2 ^ k + (if p.zk then 104 else 0) ≤ maxLeafBytes else 40 * 2 ^ k ≤ maxLeafBytes)

#guard Kat.profiles.all profileFits
-- Every schedule is in exactly one emitted contract.
#guard deployedNames.all fun n => Kat.profiles.any (·.name == n)
-- The descriptor Lean writes is the one the Rust prover absorbed: its digest is the exporter's.
#guard Kat.profiles.all fun p => vkOf p == p.vk
-- The channel: start, an absorb, and draws.
#guard chanH0 == Kat.chanH0
#guard bytesToNatBE (keccak256Bytes (natToBytesBE 32 chanH0 ++ natToBytesBE 32 (labelNat "dreggfi/statements") ++
  List.replicate 32 7)) == Kat.chanH1
#guard
  let b0 := keccak256Bytes (natToBytesBE 32 Kat.chanH1)
  let b1 := keccak256Bytes b0
  let w (b : List UInt8) (j : Nat) := bytesToNatBE ((b.drop (8 * j)).take 8)
  [w b0 0, w b0 1, w b0 2, w b0 3, w b1 0, w b1 1] == Kat.chanWords
-- Field constants: `w = gen ld` has order exactly `2^ld`.
#guard [24, 28, 32].all fun ld => powMod (gen ld) (2 ^ ld) P == 1 && powMod (gen ld) (2 ^ (ld - 1)) P == P - 1
#guard [24, 28].all fun ld => gen ld * invP (gen ld) % P == 1
#guard Kat.profiles.all fun p => p.rounds.all fun (k, ld, _, _) =>
  powMod (gen 32) (2 ^ (32 - ld)) P == gen ld &&
  powMod (invP (gen ld)) (2 ^ (ld - k)) P == invP (gen k)

/-- The kernel alone: `extMul(uint256[10])` returns `a * b`. -/
def kernelProg : EvmProg := {
  fns := #[fExtMul]
  main := selectorDispatch [
    ("extMul(uint256[10])", seqList (
      ((List.range 5).map fun l => st (EA + 32 * l) (eCalldataLoad (c (4 + 32 * l)))) ++
      ((List.range 5).map fun l => st (EB + 32 * l) (eCalldataLoad (c (164 + 32 * l)))) ++
      [.callFn fnExtMul, mstore (c 0x0c00) (c 0)] ++
      [seqList [pushNat 160, pushNat EC, .halt .returnOp]]))
  ] (revertErr "InvalidTerms()")
}

def katCtx (calldata : List UInt8) : Jaune.CallContext :=
  { (default : Jaune.CallContext) with
    caller := 0x1111111111111111111111111111111111111111
    recipient := 0x2222222222222222222222222222222222222222
    calldata := calldata
    block := { (default : Jaune.BlockContext) with
      fork := .osaka, number := 1, timestamp := 1700000000, gasLimit := 30000000, chainId := 1 } }

def katState (gas : Nat) : Jaune.Frame.State :=
  { machine := { stack := [], memory := .empty, gasLeft := gas,
                 stateGas := { left := 0, baseline := 0, spilled := 0, committedSpill := 0 }, returnData := [] }
    world := { state := .empty, transientStorage := .empty }
    substate := { logs := [], refund := 0, selfDestructs := .emptyWithCapacity,
                  accessedAddresses := .emptyWithCapacity, accessedStorageKeys := .emptyWithCapacity,
                  touchedAccounts := .emptyWithCapacity }
    trail := { createdAccounts := .emptyWithCapacity } }

def runKernel (a b : List Nat) : Option (List Nat) :=
  let cd := natToBytesBE 4 (abiSelector32 "extMul(uint256[10])").toNat ++
    (a ++ b).flatMap (natToBytesBE 32)
  match kernelProg.eval (katCtx cd) (katState 10000000) with
  | .ok e => if e.failed then none else
      some ((List.range (e.output.length / 32)).map fun i => bytesToNatBE ((e.output.drop (32 * i)).take 32))
  | .error _ => none

def chunk5 (xs : List Nat) : List (List Nat) :=
  (List.range (xs.length / 5)).map fun i => (xs.drop (5 * i)).take 5

-- The model is the Rust product on the known answers (the first pair has every limb `p - 1`).
#guard ((chunk5 Kat.extA).zip ((chunk5 Kat.extB).zip (chunk5 Kat.extC))).all fun (a, b, c) => extMulModel a b == c
-- The bytecode kernel computes it.
#guard ((chunk5 Kat.extA).zip ((chunk5 Kat.extB).zip (chunk5 Kat.extC))).all fun (a, b, c) => runKernel a b == some c

/-! ## 15. Theorems -/

/-- **The emitted bytecode runs the program.** For the code `EvmProg.compile` returns, Jaune's
`Frame.run` of that code and `(whirKeccakProgFor ps).eval` exit observationally equal, for every
schedule list `ps` (both emitted contracts), from every state with
an empty stack (`evmCompile_sound_jaune_exit`). -/
theorem whirKeccakProg_refines (ps : List Kat.Profile) (code : ByteArray)
    (hComp : (whirKeccakProgFor ps).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((whirKeccakProgFor ps).eval ctx s) :=
  evmCompile_sound_jaune_exit (whirKeccakProgFor ps) code hComp ctx hCode s hEmpty

/-- The raw coefficients of an `Ext5` product and their `X^5 = X + 5` combinations stay below
`2^128` (and so below `2^256` with room to spare) for canonical limbs: `c_1 = d_1 + d_5 + 5 d_6`
is the largest, at most `2 + 4 + 15 = 21` products of two values below `p`. -/
theorem extMul_no_overflow : 21 * (P - 1) * (P - 1) < 2 ^ 128 := by decide

/-- The unreduced values stay inside their words. Round 0's pass leaves sums of at most `2^5`
canonical values (`k <= 5`, below `2^5 p`); a later round's fold keeps `U < (2^(i+1) - 1) p` after
`i <= 3` levels (each adds a reduced product below `p`); `KP` is a multiple of `p` above both, so
`a + KP - b` never underflows and is still `a - b` mod `p`. A packed lane sums at most 32 products
of canonical values (`maxFinal` final coefficients, `2^5` round-0 positions), below `2^128`, so it
never carries into the lane above it. -/
theorem fold_bound :
    2 ^ 5 * P ≤ KP ∧ (2 ^ 4 - 1) * P ≤ KP ∧ KP % P = 0 ∧ 32 * ((P - 1) * (P - 1)) < 2 ^ 128 := by
  decide

#assert_std_axioms whirKeccakProg_refines extMul_no_overflow fold_bound

end Dreggference.Evm.WhirKeccak
