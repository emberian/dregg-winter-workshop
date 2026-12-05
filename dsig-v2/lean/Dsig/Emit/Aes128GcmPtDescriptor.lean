import Dsig.Emit.Aes128GcmDescriptor

/-! # AES-128-GCM with the plaintext: descriptor

## Statement

`aes128GcmPtDescriptor m n` extends the tag check `aes128GcmDescriptor m` with GCTR over `n`
ciphertext blocks (SP 800-38D §6.5, counters `inc32^c(J0)`, `c = 1 .. n`). A satisfying witness
commits to a key `K = keyOf` (row `0` of `aes`) and to a plaintext `P = ptOf` (the `pt` bits of
the `ctr` table) with

* `aes128GcmTag K iv aad ct = tag` (the tag check, unchanged),
* `P = gctr K iv ct`: each plaintext block is the ciphertext block XOR `E_K(ctrBlock iv (c + 2))`,
* every byte position `b` the verifier discloses is a position of the ciphertext, and `P[b]` is
  the disclosed byte.

Key and plaintext are private. Disclosure is selective: a public per-byte mask `dm` says which
plaintext bytes are public and a public column `dp` carries them, so a zkTLS client can reveal a
substring of a response and keep the rest hidden.

## Layout

The three tables of `aes128GcmDescriptor m` (`aes`, `sbox`, `gh`), their gates and their pulls are
included unchanged, so `Sat` of this descriptor gives `Sat` of the tag check and its soundness
proof applies as it is. Three tables are added; every new pull targets a new table, so no column
of the old tables changes.

* `rk` (16 rows): row `r ≤ 10` holds the bytes of round key `r`. Two pulls from `aes` (rows `0`
  and `1 .. 10`) put the round keys of `aes` there, and the row index in the tuple pins each to
  its row.
* `csb` (256 rows): a second copy of the S-box, the target of the S-box lookups of `ctr`, so that
  the multiplicity columns of `sbox` are not touched.
* `ctr` (`16 n` rows, padded to a power of two): rows `16 c .. 16 c + 15` encrypt counter block
  `c` (`ctrBlock iv (c + 2)`), with the round structure of the `aes` table: row `16 c` is the
  initial state `ctrBlock ⊕ K`, rows `16 c + r` (`r = 1 .. 10`) are round `r`, rows `11 .. 15` of a
  block are padding. Bit `8 i + t` of a family is bit `t` of byte `i`.
  * committed bits: `k` (round key of the row, pulled from `rk` by the round number `rr`), `et`
    (S-box outputs), `ed` (`a_0 ⊕ a_1` per MixColumns byte), `eo` (state leaving the row), `pt`
    (plaintext, used on row `16 c + 10`); committed bytes `es` (state entering the row).
  * public, on row `16 c`: `iv0 .. iv95`; on row `16 c + 10`: `cx0 .. cx15` (ciphertext bytes),
    `cm0 .. cm15` (`1` where the byte exists), `dm0 .. dm15` (`1` where disclosed), `dp0 .. dp15`
    (the disclosed bytes).
  * preprocessed: `idx`, `rr` (round number), selectors `ci`, `rnd`, `mc`, `fr`, `act`, and the
    counter bits `cc96 .. cc127` of `c + 2` on row `16 c`.

## Constraints added

* booleanity of every committed bit of `ctr`;
* `c_in`: on row `16 c`, `eo = ctrBlock ⊕ k` (IV bits public, counter bits preprocessed);
* the round gates of `aes` on prefix `e` (`e_d`, `e_mc`, `e_fr`), the S-box pulls `sb_e0 ..
  sb_e15` into `csb`, the chain `ctr_chain` (round `r` reads the state round `r - 1` left), and
  `ctr_k` (row key = `rk` row `rr`);
* on row `16 c + 10`: `c_ct_i`: `cm_i (cx_i - Σ_t 2^t (pt ⊕ eo)_(8 i + t)) = 0`, `c_dp_i`:
  `dm_i (dp_i - Σ_t 2^t pt_(8 i + t)) = 0`, and `c_dx_i`: `dm_i (1 - cm_i) = 0` (only a byte of
  the ciphertext is disclosed: the plaintext bits of absent bytes are free).

Cost per ciphertext block: 16 rows of `ctr` of `5 · 128 + 16` committed columns and 16 S-box
lookups per round row, linear in `n`. The bounds of `aes128GcmDescriptor` hold: packed values are
below `2^8`, row indices below `2^(cLog n)`, gate values small integers.
-/
namespace Dsig.Emit.Aes128Gcm

open Dsig.Ir
open Dsig.Emit.RealCrypto

set_option autoImplicit false

def ctrT : String := "ctr"
def rkT : String := "rk"
def csbT : String := "csb"

/-- The least `L ≥ 1` with `16 n ≤ 2^L`. -/
def cLog (n : Nat) : Nat := Nat.log2 (16 * n - 1) + 1

def ctrBitFams : List String := ["k", "et", "ed", "eo", "pt"]

def ctrBitCols : List String := ctrBitFams.flatMap fun f => (List.range 128).map (bitCol f)

/-- Bit `n` (`96 ≤ n < 128`) of `ctrBlock iv (c + 2)` on row `16 c`, `c < blocks`. -/
def ccVals (blocks T n : Nat) : List Nat :=
  (List.range T).map fun r =>
    if r % 16 == 0 && r / 16 < blocks then
      (((ctrBlock [] (r / 16 + 2)).getD (n / 8) 0).testBit (n % 8)).toNat
    else 0

def ctrColumns (n : Nat) : List EmitColumn :=
  let T := 1 <<< cLog n
  let blk := fun (p : Nat → Bool) => mask T fun r => r / 16 < n && p (r % 16)
  [.preprocessedIndex "idx",
   .preprocessedValues "rr" ((List.range T).map fun r => if r / 16 < n ∧ r % 16 ≤ 10 then r % 16 else 0),
   .preprocessedValues "ci" (blk (· == 0)),
   .preprocessedValues "rnd" (blk fun r => 1 ≤ r && r ≤ 10),
   .preprocessedValues "mc" (blk fun r => 1 ≤ r && r ≤ 9),
   .preprocessedValues "fr" (blk (· == 10)),
   .preprocessedValues "act" (blk (· ≤ 10))] ++
  ((List.range 32).map fun j => .preprocessedValues (bitCol "cc" (96 + j)) (ccVals n T (96 + j))) ++
  (List.range 96).map (fun i => .pubCol (bitCol "iv" i)) ++
  (["cx", "cm", "dm", "dp"].flatMap fun f => (List.range 16).map fun i => .pubCol (bitCol f i)) ++
  ctrBitCols.map .committed ++
  (List.range 16).map (fun i => .committed (bitCol "es" i)) ++
  [.committed "mch"]

def ctrTable (n : Nat) : EmitTable := { name := ctrT, logRows := cLog n, columns := ctrColumns n }

def rkTable : EmitTable :=
  { name := rkT, logRows := 4,
    columns := [.preprocessedIndex "idx"] ++ (List.range 16).map (fun i => .committed (bitCol "rk" i)) ++
      [.committed "mra", .committed "mr0", .committed "mrc"] }

def csbTable : EmitTable :=
  { name := csbT, logRows := 8,
    columns := [.preprocessedIndex "x", .preprocessedValues "s" sboxTable] ++
      (List.range 16).map (fun i => .committed (bitCol "me" i)) }

/-! ## Gates of `ctr` -/

def ctrBoolGates : List EmitPolyGate := ctrBitCols.map fun c => mkBoolGate s!"cb_{c}" ctrT c

/-- Bit `n` of `ctrBlock iv (c + 2)`: public IV bits, then the preprocessed counter bits. -/
def ctrInIns (n : Nat) : List EmitExpr :=
  if n < 96 then [bitE "iv" n, bitE "k" n] else [bitE "cc" n, bitE "k" n]

def ctrInitGate (n : Nat) : EmitPolyGate :=
  { name := s!"c_in{n}", table := ctrT, expr := sel "ci" (xorEq (bitE "eo" n) (ctrInIns n)) }

/-- The round gates of the `aes` table on prefix `e`, in `ctr`. -/
def ctrRoundGates : List EmitPolyGate :=
  ((List.range 128).map fun n => { dGate "e" n with name := s!"e_d{n}", table := ctrT }) ++
  ((List.range 128).map fun n => { mcGate "e" n with name := s!"e_mc{n}", table := ctrT }) ++
  ((List.range 128).map fun n => { frGate "e" n with name := s!"e_fr{n}", table := ctrT })

/-- Ciphertext byte `i` of the block is plaintext XOR keystream, where the byte exists. -/
def ctrCtGate (i : Nat) : EmitPolyGate :=
  { name := s!"c_ct{i}", table := ctrT,
    expr := sel "fr" (.mul [.col (bitCol "cm" i),
      .sub (.col (bitCol "cx" i)) (byteLE fun t => xor2E (bitE "pt" (8 * i + t)) (bitE "eo" (8 * i + t)))]) }

/-- A disclosed plaintext byte is the committed one. -/
def ctrDpGate (i : Nat) : EmitPolyGate :=
  { name := s!"c_dp{i}", table := ctrT,
    expr := sel "fr" (.mul [.col (bitCol "dm" i), .sub (.col (bitCol "dp" i)) (packLE "pt" i)]) }

/-- Only a byte that exists is disclosed. -/
def ctrDxGate (i : Nat) : EmitPolyGate :=
  { name := s!"c_dx{i}", table := ctrT,
    expr := sel "fr" (.mul [.col (bitCol "dm" i), .sub (.const 1) (.col (bitCol "cm" i))]) }

def ctrGates : List EmitPolyGate :=
  ctrBoolGates ++ (List.range 128).map ctrInitGate ++ ctrRoundGates ++
  (List.range 16).map ctrCtGate ++ (List.range 16).map ctrDpGate ++ (List.range 16).map ctrDxGate

/-! ## Pulls -/

def rkTuple : List EmitExpr := .col "idx" :: bytesOf (byteE "rk")

/-- Round keys `1 .. 10` of `aes` into `rk`. -/
def rkFromRounds : EmitLogUpPull :=
  { name := "rk_rnd", source := aesT, target := rkT, selector := .col "rnd", multiplicity := "mra",
    sourceTuple := .col "idx" :: bytesOf (packLE "k"), targetTuple := rkTuple }

/-- Round key `0` (the key) of `aes` into `rk`. -/
def rkFromKey : EmitLogUpPull :=
  { name := "rk_r0", source := aesT, target := rkT, selector := .col "r0", multiplicity := "mr0",
    sourceTuple := .col "idx" :: bytesOf (packLE "k"), targetTuple := rkTuple }

/-- The round key of a `ctr` row is row `rr` of `rk`. -/
def ctrKey : EmitLogUpPull :=
  { name := "ctr_k", source := ctrT, target := rkT, selector := .col "act", multiplicity := "mrc",
    sourceTuple := .col "rr" :: bytesOf (packLE "k"), targetTuple := rkTuple }

/-- Round `r` reads the state round `r - 1` of the same block left. -/
def ctrChain : EmitLogUpPull :=
  { name := "ctr_chain", source := ctrT, target := ctrT, selector := .col "rnd", multiplicity := "mch",
    sourceTuple := prevIdx :: bytesOf (byteE "es"), targetTuple := .col "idx" :: bytesOf (packLE "eo") }

def ctrSbPull (i : Nat) : EmitLogUpPull :=
  { name := s!"sb_e{i}", source := ctrT, target := csbT, selector := .col "rnd",
    multiplicity := bitCol "me" i, sourceTuple := [.col (bitCol "es" i), packLE "et" i],
    targetTuple := [.col "x", .col "s"] }

def ctrPulls : List EmitLogUpPull :=
  [rkFromRounds, rkFromKey, ctrKey, ctrChain] ++ (List.range 16).map ctrSbPull

/-! ## The descriptor -/

/-- AES-128-GCM tag check for a GHASH input of `m` blocks, and GCTR over `n` ciphertext blocks
with a committed plaintext and selective disclosure. -/
def aes128GcmPtDescriptor (m n : Nat) : CanonicalDescriptor :=
  { tables := (aes128GcmDescriptor m).tables ++ [rkTable, csbTable, ctrTable n]
    polyGates := (aes128GcmDescriptor m).polyGates ++ ctrGates
    logupPulls := (aes128GcmDescriptor m).logupPulls ++ ctrPulls
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [] }

/-- The pinned shapes, those of the tag check with their ciphertext block counts: GCM test case
2 (`m = 2`, `n = 1`), 20 bytes of AAD and up to 16 of ciphertext (`m = 4`, `n = 1`), and GCM test
case 4 (`m = 7`, `n = 4`). -/
def aes128GcmPtEmittedDescriptors : List (String × CanonicalDescriptor) := [
  ("aes128_gcm_pt_m2_n1", aes128GcmPtDescriptor 2 1),
  ("aes128_gcm_pt_m4_n1", aes128GcmPtDescriptor 4 1),
  ("aes128_gcm_pt_m7_n4", aes128GcmPtDescriptor 7 4)
]

#guard aes128GcmPtEmittedDescriptors.all (fun (_, d) => (validateDescriptor d).isOk)

end Dsig.Emit.Aes128Gcm
