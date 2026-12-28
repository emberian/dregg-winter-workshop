-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Lane

/-!
# A check of an ML-DSA-65 signature as regions of a book

FIPS 204's verification (`Dsig.Emit.MlDsa.verifyDecoded`) in sixteen regions, whose arrays the prover lays in the memory and the regions check. A memory of a book holds one value a cell, for ever, so
what one region finds true of an array is true for the next.

An array of words is two words a cell. A polynomial's cell `i < 128` has the coefficients `i` and `i + 128`, which are what the first layer of the transform combines, and every layer after it when the
coefficients are laid with their numbers turned one bit further: layer `l` has at the place `rotl l j` what FIPS 204 has at `j`. So all layers are the same lanes (`nttProg`), and the last is in order again.

The optional shape arguments default to the wallet’s ML-DSA-65 parameters. The pqtlsn book specializes the same lanes for ML-DSA-87.

Coefficients are reduced as far as the next product needs and no further: `redW` leaves less than `2 ^ 24 + 2 ^ 14`, and eight layers less than `2 ^ 28`.

| Region | A lane |
|---|---|
| `sponge` | a permutation of SHAKE: a block in, or none, and the 21 words out. Twelve rounds are the lane's own rows, twelve the hash port's |
| `zeta` | one of the 256 roots, from one before it |
| `ntt` | a butterfly of a layer |
| `ntts` | a polynomial's transform; of the signature's first five, their size too |
| `range` | eight coefficients of `z` |
| `chal` | two coefficients of the challenge, from its two masks |
| `unpack`, `field` | 64 coefficients of `t1` out of the key; two of them |
| `expand`, `block`, `reject` | a polynomial of `A`; a block of its stream; a candidate of three bytes |
| `ball` | a byte of `SampleInBall`, whose polynomial is two masks of 256 bits |
| `hint` | two coefficients of `w1` from `w` and the hint, and how many hints |
| `row` | a row of the equation: its `t1`, its `w1` as it is hashed, its product |
| `mult` | a product of a row, all transformed |
| `sig` | a signature: the key's name, the message, what is hashed, and all of the above |
-/

namespace PanZk.Zkvm.MlDsaBook

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word DW dwAt readD allocD sameD)
open Dsig.Compiler.SlabKeccak (roundRows rcF)

set_option autoImplicit false

/-! ## Pieces -/

/-- The first twelve rounds of Keccak-f[1600]. The other twelve are the hash port's permutation. -/
def firstHalfCircuit : WordCircuit where
  numWords := 325
  inputWords := 25
  outputOffset := 300
  outputWords := 25
  andRows := ((List.range 12).flatMap fun k => roundRows (25 * k) (rcF k)).map slabRowToWord
  mulRows := []

def firstHalf : HostedCircuit := ⟨firstHalfCircuit, rfl⟩

/-- A hosted circuit on these words: its outputs. -/
def blockW (c : HostedCircuit) (ins : List (W .u64)) : SemM (List (W .u64)) := fun _ => do
  let a ← CertSP.emitOp (.block c (ins.map W.id)) rfl
  return (List.range c.val.outputWords).map fun i => ⟨a + i⟩

/-- The hash port's permutation of 25 words. -/
def permW (st : List (W .u64)) : SemM (List (W .u64)) := fun _ => do
  let a ← CertSP.emitOp (.hashAl (st.map W.id) 25) rfl
  return (List.range 25).map fun i => ⟨a + i⟩

def keccakW (st : List (W .u64)) : SemM (List (W .u64)) := do
  let x ← blockW firstHalf st
  permW x

/-- The `n` cells from `p + k`, as `2 n` words. -/
def cellsW (p : W .u64) : Nat → Nat → SemM (List (W .u64))
  | _, 0 => pure []
  | k, n + 1 => do
    let a ← addKW p (BitVec.ofNat 64 k)
    let c ← consReadW a.toConsPtr
    let r ← cellsW p (k + 1) n
    pure (c.1 :: c.2 :: r)

/-- The words are the same, as far as both lists go. -/
def sameL : List (W .u64) → List (W .u64) → SemM Unit
  | x :: xs, y :: ys => do
    requireEqW x y
    sameL xs ys
  | _, _ => pure ()

/-- Each of the words is this one. -/
def allW (c : W .u64) : List (W .u64) → SemM Unit
  | x :: xs => do
    requireEqW x c
    allW c xs
  | [] => pure ()

/-- `n` words of `l`, from its first or from its second. -/
def fromW (second : W .mask) : List (W .u64) → Nat → SemM (List (W .u64))
  | x :: y :: l, n + 1 => do
    let w ← muxW second y x
    let r ← fromW second (y :: l) n
    pure (w :: r)
  | _, _ => pure []

def xorL : List (W .u64) → List (W .u64) → SemM (List (W .u64))
  | x :: xs, y :: ys => do
    let z ← x ^w y
    let r ← xorL xs ys
    pure (z :: r)
  | _, ys => pure ys

/-- The words as one number, without its `k` low bits; `0 < k < 64`. -/
def shiftL (k : Nat) : List (W .u64) → SemM (List (W .u64))
  | x :: y :: l => do
    let a ← shrW x (UInt8.ofNat k)
    let b ← shlW y (UInt8.ofNat (64 - k))
    let w ← a ^w b
    let r ← shiftL k (y :: l)
    pure (w :: r)
  | [x] => do
    let a ← shrW x (UInt8.ofNat k)
    pure [a]
  | [] => pure []

/-- The `k` low bits, `0 < k < 64`. -/
def lowW (k : Nat) (x : W .u64) : SemM (W .u64) := do
  let a ← shlW x (UInt8.ofNat (64 - k))
  shrW a (UInt8.ofNat (64 - k))

def qW : Word := 8380417#64

/-- `x` modulo `q` once more: `2 ^ 23` is `2 ^ 13 - 1`, so the part of `x` above 23 bits comes down to thirteen places up less itself. -/
def foldW (x : W .u64) : SemM (W .u64) := do
  let hi ← shrW x 23
  let up ← shlW hi 23
  let lo ← x ^w up
  let mid ← shlW hi 13
  let a ← lo +w mid
  a -w hi

/-- `x < 2 ^ 53` modulo `q`, below `2 ^ 24 + 2 ^ 14`. -/
def redW (x : W .u64) : SemM (W .u64) := do
  let a ← foldW x
  let b ← foldW a
  foldW b

/-- `acc` and `v` times the `n` bits of `a` from the `k`th on, in their places. A book that L1 checks has no products of its own: the steps of a sum are rows like any other. -/
def timesW (a v : W .u64) : Nat → Nat → W .u64 → SemM (W .u64)
  | _, 0, acc => pure acc
  | k, n + 1, acc => do
    let s ← shrW a (UInt8.ofNat k)
    let m ← bit0W s
    let y ← shlW v (UInt8.ofNat k)
    let t ← acc +w y
    let acc' ← muxW m t acc
    timesW a v (k + 1) n acc'

/-- `a v` modulo `q`, for `a` of 25 bits. -/
def mulRedW (zero a v : W .u64) : SemM (W .u64) := do
  let x ← timesW a v 0 25 zero
  redW x

/-- Go on with the next lane of this region when `more`, or return `ret`. -/
def loopW (region : Word) (more : W .mask) (a0 a1 : W .u64) (carry : List (W .u64)) (ret : W .u64) : SemM (W .u64) := do
  let k ← constW region
  let r ← withGuard more (callNextW k a0 a1 carry)
  muxW more r ret

/-! ## Regions -/

def cSponge : Word := 1#64
def cZeta : Word := 2#64
def cNtt : Word := 3#64
def cNtts : Word := 4#64
def cRange : Word := 5#64
def cChal : Word := 6#64
def cUnpack : Word := 7#64
def cField : Word := 8#64
def cExpand : Word := 9#64
def cBlock : Word := 10#64
def cReject : Word := 11#64
def cBall : Word := 12#64
def cHint : Word := 13#64
def cRow : Word := 14#64
def cMult : Word := 15#64
def cSig : Word := 16#64

/-- The carried words from the `i`th on, `n` of them. -/
def carried (i n : Nat) : List (W .u64) := (List.range n).map fun j => ⟨2 + i + j⟩

/-- `arg1` permutations, continuing at the supplied region number. Carried: the state; whether the block starts at the second word of the cell `arg0`; whether there are blocks; where the outputs are. A block is 17 words. -/
def spongeProgAt (self : Word) : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let half ← carryInW 25 .mask
  let has ← carryInW 26 .mask
  let o ← carryInW 27
  let zero ← constW 0#64
  let one ← constW 1#64
  let m ← withGuard has (cellsW p 0 9)
  let w ← fromW half m 17
  let x ← xorL w (carried 0 25)
  let y ← keccakW x
  let out ← cellsW o 0 11
  sameL (out.take 21) y
  let up ← muxW half one zero
  let p₁ ← addKW p 8#64
  let p' ← p₁ +w up
  let half' ← ~w half
  let o' ← addKW o 11#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW self more p' n' (y ++ [(⟨half'.id⟩ : W .u64), ⟨has.id⟩, o']) zero

def spongeProg : SemM (W .u64) := spongeProgAt cSponge

/-- The factor that takes the roots below `h` to those from `h` on: `1753 ^ (128 / h)`. It is told by the bits of `h`. -/
def factorW (h : W .u64) : List (Nat × Word) → W .u64 → SemM (W .u64)
  | (k, c) :: l, acc => do
    let s ← shrW h (UInt8.ofNat k)
    let m ← bit0W s
    let x ← constW c
    let acc' ← muxW m x acc
    factorW h l acc'
  | [], acc => pure acc

/-- By the place of its bit in `h`. -/
def factors : List (Nat × Word) := [(0, 4808194#64), (1, 3765607#64), (2, 5178923#64), (3, 7778734#64), (4, 5010068#64), (5, 3602218#64), (6, 3073009#64), (7, 1753#64)]

/-- `2`: the root numbered `arg1 + h`, from the one numbered `arg1 < h`. The table at `arg0` has the roots `i` and `i + 128` in its cell `i`. Carried: `h`, from 128 down to 1. -/
def zetaProg : SemM (W .u64) := do
  let z ← arg0W
  let r ← arg1W
  let h ← carryInW 0
  let zero ← constW 0#64
  let one ← constW 1#64
  let top ← constW 128#64
  let first ← h === top
  let a ← z +w r
  let c ← consReadW a.toConsPtr
  let g ← factorW h factors zero
  let t ← mulRedW zero g c.1
  let later ← ~w first
  let b ← a +w h
  let d ← withGuard later (consReadW b.toConsPtr)
  let x ← muxW first c.2 d.1
  requireEqW x t
  let r₁ ← r +w one
  let wrap ← r₁ === h
  let r' ← muxW wrap zero r₁
  let h₁ ← shrW h 1
  let h' ← muxW wrap h₁ h
  let more ← neZeroW h'
  loopW cZeta more z r' [h'] zero

/-- `3`: the butterfly `i` of the layer `h = 2 ^ l`, of the cell `arg0`. Its results are the places `2 i` and `2 i + 1` of the next layer: the cell `arg1` and the one after it, whose first words are for `i < 64`.
Carried: the roots, `i`, `h`. -/
def nttProg : SemM (W .u64) := do
  let p ← arg0W
  let o ← arg1W
  let z ← carryInW 0
  let i ← carryInW 1
  let h ← carryInW 2
  let zero ← constW 0#64
  let one ← constW 1#64
  let top ← constW 128#64
  let last ← h === top
  let hm ← h -w one
  let lo ← i &&w hm
  let up ← muxW last zero h
  let m ← lo +w up
  let a ← z +w m
  let c ← consReadW a.toConsPtr
  let w ← muxW last c.2 c.1
  let x ← consReadW p.toConsPtr
  let t ← mulRedW zero w x.2
  let s ← x.1 +w t
  let u ← addKW x.1 25141251#64
  let d ← u -w t
  let i₆ ← shrW i 6
  let half ← bit0W i₆
  let y₁ ← consReadW o.toConsPtr
  let o₂ ← addKW o 1#64
  let y₂ ← consReadW o₂.toConsPtr
  let v₁ ← muxW half y₁.2 y₁.1
  let v₂ ← muxW half y₂.2 y₂.1
  requireEqW v₁ s
  requireEqW v₂ d
  let i₁ ← i +w one
  let wrap ← i₁ === top
  let i' ← muxW wrap zero i₁
  let h₁ ← shlW h 1
  let h' ← muxW wrap h₁ h
  let p' ← addKW p 1#64
  let c64 ← constW 64#64
  let mid ← i₁ === c64
  let back ← constW 0xFFFFFFFFFFFFFF82#64
  let two ← constW 2#64
  let step ← muxW mid back two
  let o' ← o +w step
  let fin ← wrap &&w last
  let more ← ~w fin
  loopW cNtt more p' o' [z, i', h'] zero

/-- `4`: `arg1` polynomials left, whose nine layers are one after another from `arg0`. The first five of the eighteen are `z`'s. Carried: the roots. -/
def nttsProg (nonZ : Word := 13#64) : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let z ← carryInW 0
  let zero ← constW 0#64
  let one ← constW 1#64
  let others ← constW nonZ
  let ofZ ← others <w n
  let r32 ← constW 32#64
  let kr ← constW cRange
  let _ ← withGuard ofZ (callW kr p r32)
  let o ← addKW p 128#64
  let kn ← constW cNtt
  let _ ← callW kn p o [z, zero, one]
  let p' ← addKW p 1152#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cNtts more p' n' [z] zero

/-- `5`: `arg1` times eight coefficients from `arg0` on, each `q + z` with `|z| < gamma1 - beta`. -/
def rangeProg (minZ : Word := 7856326#64) (spanZ : Word := 1048183#64) : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let least ← constW minZ
  let room ← constW spanZ
  let c ← cellsW p 0 4
  rangeL least room c
  let p' ← addKW p 4#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cRange more p' n' [] zero
where
  rangeL (least room : W .u64) : List (W .u64) → SemM Unit
    | x :: l => do
      let d ← x -w least
      requireLtW d room
      rangeL least room l
    | [] => pure ()

/-- `1`, `q - 1` or `0`, by the lowest bits of the two masks. -/
def signW (one minus zero p n : W .u64) : SemM (W .u64) := do
  let a ← bit0W p
  let b ← bit0W n
  let c ← muxW b minus zero
  muxW a one c

/-- `6`: `arg1` cells of the challenge from `arg0` on. Carried: the masks of its ones and of its minus ones, without the bits that were read; the low and the high half of a mask move on alike. -/
def chalProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let minus ← constW 8380416#64
  let c ← consReadW p.toConsPtr
  let a ← signW one minus zero ⟨2⟩ ⟨6⟩
  let b ← signW one minus zero ⟨4⟩ ⟨8⟩
  requireEqW c.1 a
  requireEqW c.2 b
  let p₀ ← shiftL 1 (carried 0 2)
  let p₁ ← shiftL 1 (carried 2 2)
  let n₀ ← shiftL 1 (carried 4 2)
  let n₁ ← shiftL 1 (carried 6 2)
  let p' ← addKW p 1#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cChal more p' n' (p₀ ++ p₁ ++ (n₀ ++ n₁)) zero

/-- `7`: 32 cells of a row of `t1 * 2 ^ 13` at `arg1`, out of the ten words of the key that begin at `arg0` and ten cells after it, at the first or the second word. Carried: which, and how many are left. -/
def unpackProg : SemM (W .u64) := do
  let p ← arg0W
  let o ← arg1W
  let half ← carryInW 0 .mask
  let n ← carryInW 1
  let zero ← constW 0#64
  let one ← constW 1#64
  let lo ← cellsW p 0 3
  let hi ← cellsW p 10 3
  let a ← fromW half lo 5
  let b ← fromW half hi 5
  let k ← constW cField
  let m ← constW 32#64
  let _ ← callW k o m (a ++ b)
  let up ← muxW half one zero
  let p₁ ← addKW p 2#64
  let p' ← p₁ +w up
  let o' ← addKW o 32#64
  let half' ← ~w half
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cUnpack more p' o' [⟨half'.id⟩, n'] zero

/-- Ten bits, thirteen places up. -/
def tenW (x : W .u64) : SemM (W .u64) := do
  let a ← shlW x 54
  shrW a 41

/-- `8`: `arg1` cells from `arg0` on, ten bits a coefficient. Carried: what is left of the two streams of five words. -/
def fieldProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let c ← consReadW p.toConsPtr
  let a ← tenW ⟨2⟩
  let b ← tenW ⟨7⟩
  requireEqW c.1 a
  requireEqW c.2 b
  let x ← shiftL 10 (carried 0 5)
  let y ← shiftL 10 (carried 5 5)
  let p' ← addKW p 1#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cField more p' n' (x ++ y) zero

/-- `9`: the polynomial of `A` at `arg1`, from the stream that is squeezed to `arg0`. Carried: `rho`, the row, the column, and how many are left. -/
def expandProg (ell : Word := 5#64) : SemM (W .u64) := do
  let o ← arg0W
  let a ← arg1W
  let r ← carryInW 4
  let s ← carryInW 5
  let n ← carryInW 6
  let zero ← constW 0#64
  let one ← constW 1#64
  let pad ← constW 0x1F0000#64
  let r8 ← shlW r 8
  let x ← s ^w r8
  let w ← x ^w pad
  let stop ← constW 0x8000000000000000#64
  let six ← constW 6#64
  let ks ← constW cSponge
  let _ ← callW ks zero six (carried 0 4 ++ [w] ++ List.replicate 15 zero ++ [stop] ++ List.replicate 4 zero ++ [zero, zero, o])
  let kb ← constW cBlock
  let _ ← callW kb o six [a, zero]
  let s₁ ← s +w one
  let width ← constW ell
  let wrap ← s₁ === width
  let s' ← muxW wrap zero s₁
  let r₁ ← r +w one
  let r' ← muxW wrap r₁ r
  let o' ← addKW o 66#64
  let a' ← addKW a 128#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cExpand more o' a' (carried 0 4 ++ [r', s', n']) zero

/-- `10`: the candidates of the block at `arg0`, of `arg1` that are left. Carried: the polynomial, and how many coefficients it has. It has all of them in the end. -/
def blockProg : SemM (W .u64) := do
  let o ← arg0W
  let n ← arg1W
  let a ← carryInW 0
  let c ← carryInW 1
  let zero ← constW 0#64
  let one ← constW 1#64
  let b ← cellsW o 0 11
  let k ← constW cReject
  let m ← constW 56#64
  let c' ← callW k a m (c :: b.take 21)
  let full ← constW 256#64
  let done ← c' === full
  let more ← ~w done
  let n' ← n -w one
  withGuard more (do
    let some_ ← neZeroW n'
    requireW some_)
  let o' ← addKW o 11#64
  loopW cBlock more o' n' [a, c'] zero

/-- `11`: the next three bytes, of `arg1` times that are left. 23 bits of them that are below `q` are the next coefficient, when one is wanted. Carried: how many there are, and the stream. The number at the end is returned. -/
def rejectProg : SemM (W .u64) := do
  let a ← arg0W
  let n ← arg1W
  let c ← carryInW 0
  let zero ← constW 0#64
  let one ← constW 1#64
  let v ← lowW 23 ⟨3⟩
  let bound ← constW qW
  let ok ← v <w bound
  let full ← constW 256#64
  let isFull ← c === full
  let wants ← ~w isFull
  let take ← ok &&w wants
  let i ← lowW 7 c
  let at_ ← a +w i
  let c7 ← shrW c 7
  let high ← bit0W c7
  withGuard take (do
    let x ← consReadW at_.toConsPtr
    let w ← muxW high x.2 x.1
    requireEqW w v)
  let up ← muxW take one zero
  let c' ← c +w up
  let b ← shiftL 24 (carried 1 21)
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cReject more a n' (c' :: b) c'

/-- `2 ^ (b mod 64)`, by the bits of `b` from the `k`th on. -/
def powW (b : W .u64) : Nat → Nat → W .u64 → SemM (W .u64)
  | _, 0, x => pure x
  | k, n + 1, x => do
    let s ← shrW b (UInt8.ofNat k)
    let m ← bit0W s
    let y ← shlW x (UInt8.ofNat (2 ^ k))
    let x' ← muxW m y x
    powW b (k + 1) n x'

/-- The mask of 256 bits with the one bit `b < 256`. -/
def oneHotW (one zero b : W .u64) : SemM (List (W .u64)) := do
  let x ← powW b 0 6 one
  let b₆ ← shrW b 6
  let h₆ ← bit0W b₆
  let b₇ ← shrW b 7
  let h₇ ← bit0W b₇
  let l ← muxW h₆ zero x
  let h ← muxW h₆ x zero
  let w₀ ← muxW h₇ zero l
  let w₁ ← muxW h₇ zero h
  let w₂ ← muxW h₇ l zero
  let w₃ ← muxW h₇ h zero
  pure [w₀, w₁, w₂, w₃]

/-- Whether the mask `m` has the bit of `b`. -/
def hasW : List (W .u64) → List (W .u64) → W .u64 → SemM (W .u64)
  | x :: xs, y :: ys, acc => do
    let a ← x &&w y
    let o ← acc ||w a
    hasW xs ys o
  | _, _, acc => pure acc

/-- The mask `m` after a swap: at the bit of `i` stands `old`, and at the bit of `b`, after that, `new`; or `m` when `keep` is off. -/
def swapL (go old new : W .mask) : List (W .u64) → List (W .u64) → List (W .u64) → SemM (List (W .u64))
  | m :: ms, i :: is, b :: bs => do
    let x ← m ^w (⟨old.id⟩ : W .u64)
    let y ← x &&w i
    let u ← m ^w y
    let v ← u ^w (⟨new.id⟩ : W .u64)
    let w ← v &&w b
    let t ← u ^w w
    let r ← muxW go t m
    let rest ← swapL go old new ms is bs
    pure (r :: rest)
  | _, _, _ => pure []

/-- The mask with its bit one place up, when `go`. -/
def nextL (go : W .mask) : W .u64 → List (W .u64) → SemM (List (W .u64))
  | below, x :: l => do
    let a ← shlW x 1
    let b ← shrW below 63
    let y ← a ^w b
    let r ← muxW go y x
    let rest ← nextL go x l
    pure (r :: rest)
  | _, [] => pure []

/-- `12`: the next byte `b` of `arg1`, when the coefficient `i = arg0` is next. Carried: the signs left, the masks of the ones and of the minus ones, the mask of `i`, and the 33 words of the stream. It returns the two
masks when all is done. -/
def ballProg : SemM (W .u64) := do
  let i ← arg0W
  let n ← arg1W
  let signs ← carryInW 0
  let pos := carried 1 4
  let neg := carried 5 4
  let at_ := carried 9 4
  let zero ← constW 0#64
  let one ← constW 1#64
  let b ← lowW 8 ⟨15⟩
  let go ← b <=w i
  let hot ← oneHotW one zero b
  let pb ← hasW pos hot zero
  let nb ← hasW neg hot zero
  let pm ← neZeroW pb
  let nm ← neZeroW nb
  let minus ← bit0W signs
  let plus ← ~w minus
  let pos' ← swapL go pm plus pos at_ hot
  let neg' ← swapL go nm minus neg at_ hot
  let at' ← nextL go zero at_
  let s₁ ← shrW signs 1
  let signs' ← muxW go s₁ signs
  let i₁ ← i +w one
  let i' ← muxW go i₁ i
  let buf ← shiftL 8 (carried 13 33)
  let n' ← n -w one
  let full ← constW 256#64
  let done ← i' === full
  let more ← ~w done
  let k ← constW cBall
  let r ← withGuard more (do
    let some_ ← neZeroW n'
    requireW some_
    callNextW k i' n' (signs' :: (pos' ++ neg' ++ at' ++ buf)))
  let e ← withGuard done (do
    let x ← allocD (dw pos')
    let y ← allocD (dw neg')
    consAllocW x.fromHashPtr y.fromHashPtr)
  muxW more r (⟨e.id⟩ : W .u64)
where
  dw (l : List (W .u64)) : DW := ⟨l.getD 0 ⟨0⟩, l.getD 1 ⟨0⟩, l.getD 2 ⟨0⟩, l.getD 3 ⟨0⟩⟩

/-- `UseHint(h, w)` for `w < q`, in the four highest bits. With `t = w + gamma2 - 1`, the high part is `t / (2 gamma2)`, one more than `t / 2 ^ 19` or that; and the low part is above `0` when `t` leaves `gamma2` or more. -/
def useHintW (zero one : W .u64) (w h : W .u64) : SemM (W .u64) := do
  let bound ← constW qW
  requireLtW w bound
  let hh ← shrW h 1
  requireEqW hh zero
  let t ← addKW w 261887#64
  let a ← shrW t 19
  let a₁ ← shlW a 19
  let l ← t ^w a₁
  let a₂ ← shlW a 9
  let r ← l +w a₂
  let whole ← constW 523776#64
  let over ← whole <=w r
  let b ← muxW over one zero
  let c ← a +w b
  let less ← muxW over whole zero
  let r' ← r -w less
  let g ← constW 261888#64
  let above ← g <=w r'
  let minus ← constW 0xFFFFFFFFFFFFFFFF#64
  let d ← muxW above one minus
  let hm ← bit0W h
  let e ← muxW hm d zero
  let s ← c +w e
  shlW s 60

/-- `13`: the cell `arg0` of `w`, of `arg1` that are left. Carried: where the hints are; where the words of `w1` go, two halves of a row side by side; the two words so far; the hints so far; and the cell's place among
sixteen. The number of hints is returned. -/
def hintProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let hp ← carryInW 0
  let g ← carryInW 1
  let lo ← carryInW 2
  let hi ← carryInW 3
  let c ← carryInW 4
  let i ← carryInW 5
  let zero ← constW 0#64
  let one ← constW 1#64
  let w ← consReadW p.toConsPtr
  let h ← consReadW hp.toConsPtr
  let x ← useHintW zero one w.1 h.1
  let y ← useHintW zero one w.2 h.2
  let l₁ ← shrW lo 4
  let lo' ← l₁ ^w x
  let h₁ ← shrW hi 4
  let hi' ← h₁ ^w y
  let c₁ ← c +w h.1
  let c' ← c₁ +w h.2
  let end_ ← constW 15#64
  let wrap ← i === end_
  withGuard wrap (do
    let o ← consReadW g.toConsPtr
    requireEqW o.1 lo'
    requireEqW o.2 hi')
  let up ← muxW wrap one zero
  let g' ← g +w up
  let i₁ ← i +w one
  let i' ← muxW wrap zero i₁
  let p' ← addKW p 1#64
  let hp' ← addKW hp 1#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cHint more p' n' [hp', g', lo', hi', c', i'] c'

/-- `15`: a product of a row's equation, `a_0 z_0 + ... + a_4 z_4 = c t + w` modulo `q`, all transformed: of one coefficient after another, the first word of a cell and then the second, six products each. `arg0`: the cell in the
row's part of the matrix, whose polynomials are 128 cells apart; `arg1` cells are left. Carried: the cell of `z_0`, with the others and the challenge after it, 1152 cells apart; that of the row's `t1`, with its `w` 6912 after
it; which product; which word; and the sum so far. -/
def multProg (ell : Word := 5#64) (wOffset : Word := 6912#64) : SemM (W .u64) := do
  let a ← arg0W
  let n ← arg1W
  let z ← carryInW 0
  let t ← carryInW 1
  let j ← carryInW 2
  let half ← carryInW 3 .mask
  let acc ← carryInW 4
  let zero ← constW 0#64
  let one ← constW 1#64
  let width ← constW ell
  let last ← j === width
  let j₇ ← shlW j 7
  let j₁₀ ← shlW j 10
  let k ← j₇ ^w j₁₀
  let pa ← a +w j₇
  let pz ← z +w k
  let p ← muxW last pz pa
  let q ← muxW last t pz
  let c ← consReadW p.toConsPtr
  let d ← consReadW q.toConsPtr
  let x ← muxW half c.2 c.1
  let v ← muxW half d.2 d.1
  let x' ← foldW x
  let y ← mulRedW zero x' v
  let three ← constW 25141251#64
  let e ← three -w y
  let u ← muxW last e y
  let sum ← acc +w u
  withGuard last (do
    let b ← addKW t wOffset
    let r ← consReadW b.toConsPtr
    let w ← muxW half r.2 r.1
    let g ← addKW sum 268173344#64
    let g' ← g -w w
    let r ← redW g'
    let q ← constW qW
    let none_ ← r === zero
    let once ← r === q
    let ok ← none_ ||w once
    requireW ok)
  let j₁ ← j +w one
  let j' ← muxW last zero j₁
  let half' ← half ^w last
  let acc' ← muxW last zero sum
  let both ← last &&w half
  let step ← muxW both one zero
  let a' ← a +w step
  let z' ← z +w step
  let t' ← t +w step
  let n' ← n -w step
  let more ← neZeroW n'
  loopW cMult more a' n' [z', t', j', ⟨half'.id⟩, acc'] zero

/-- `14`: a row, of `arg1` that are left. `arg0` is where its `t1` is in the key. Carried: its `t1` to be transformed, with its `w` after it; its hints; its `w1` by halves; its `w1` where it is hashed; its row of `A`; the
transforms of `z`; and the hints so far, whose number is returned. -/
def rowProg (wOffset : Word := 6912#64) (rowStride : Word := 640#64) : SemM (W .u64) := do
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
  let wa ← addKW t wOffset
  let c' ← callW kh wa m [h, g, zero, zero, c, zero]
  let x ← cellsW g 0 8
  let y ← cellsW w 0 8
  sameL (evens x) (y.take 8)
  sameL (odds x) (y.drop 8)
  let km ← constW cMult
  let ta ← addKW t 1024#64
  let _ ← callW km a m [z, ta, zero, zero, zero]
  let p' ← addKW p 20#64
  let t' ← addKW t 1152#64
  let h' ← addKW h 128#64
  let g' ← addKW g 8#64
  let w' ← addKW w 8#64
  let a' ← addKW a rowStride
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cRow more p' n' [t', h', g', w', a', z, c'] c'
where
  evens : List (W .u64) → List (W .u64)
    | x :: _ :: l => x :: evens l
    | _ => []
  odds : List (W .u64) → List (W .u64)
    | _ :: y :: l => y :: odds l
    | _ => []

/-! ### Where a signature's arrays are, in cells from its first -/

/-- The key and its padding. -/
def aKey : Nat := 0
/-- The challenge's hash. -/
def aHash : Nat := 128
/-- What it is the hash of, and the padding. -/
def aW1 : Nat := 132
/-- `w1` by halves of rows. -/
def aHalves : Nat := 192
/-- Eighteen polynomials with their layers: `z`, the challenge, `t1`, `w`. -/
def aPoly : Nat := 256
/-- `A`, transformed. -/
def aMatrix : Nat := 20992
/-- What the sponges give. -/
def aOut : Nat := 24832
/-- The hints. -/
def aHints : Nat := 27136
/-- How many cells a signature has. -/
def sigCells : Nat := 27904

/-- `16`: the signature at `arg0`, with the table of roots at `arg1`, is of the message `d` by the key whose name is `dev`. Carried: `dev`, `d`. -/
def sigProg : SemM (W .u64) := do
  let b ← arg0W
  let roots ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let yes ← constW 0xFFFFFFFFFFFFFFFF#64
  let pad ← constW 0x1F#64
  let stop ← constW 0x8000000000000000#64
  let ks ← constW cSponge
  let z25 := List.replicate 25 zero
  let ptr := fun k => addKW b (BitVec.ofNat 64 k)
  -- The key's hash, and its name.
  let tail ← cellsW b (aKey + 122) 6
  sameL (tail.take 11) (pad :: (List.replicate 9 zero ++ [stop]))
  let o₀ ← ptr aOut
  let c15 ← constW 15#64
  let _ ← callW ks b c15 (z25 ++ [zero, yes, o₀])
  let tr ← cellsW b (aOut + 154) 4
  sameL (carried 0 4) tr
  -- The message's.
  let w₈ ← constW 0x2f67676572641200#64
  let w₉ ← constW 0x656c6c61772d7170#64
  let w₁₀ ← constW 0x31762f74#64
  let d₀ ← shlW ⟨6⟩ 32
  let m₁₀ ← d₀ ^w w₁₀
  let m₁₁ ← joinW ⟨6⟩ ⟨7⟩
  let m₁₂ ← joinW ⟨7⟩ ⟨8⟩
  let m₁₃ ← joinW ⟨8⟩ ⟨9⟩
  let m₁₄ ← shrW ⟨9⟩ 32
  let m₁₆ ← constW 0x801F000000000000#64
  let o₁ ← ptr (aOut + 165)
  let _ ← callW ks zero one (tr ++ [w₈, w₉, m₁₀, m₁₁, m₁₂, m₁₃, m₁₄, zero, m₁₆] ++ List.replicate 8 zero ++ [zero, zero, o₁])
  let mu ← cellsW b (aOut + 165) 4
  let mu' ← cellsW b aW1 4
  sameL mu mu'
  -- The hash of `mu` and `w1` is the signature's.
  let tail' ← cellsW b (aW1 + 52) 8
  sameL (tail'.take 15) (pad :: (List.replicate 13 zero ++ [stop]))
  let w ← ptr aW1
  let o₂ ← ptr (aOut + 176)
  let c7 ← constW 7#64
  let _ ← callW ks w c7 (z25 ++ [zero, yes, o₂])
  let h ← cellsW b (aOut + 242) 3
  let ct ← cellsW b aHash 3
  sameL h ct
  -- The challenge of that hash.
  let o₃ ← ptr (aOut + 253)
  let two ← constW 2#64
  let _ ← callW ks zero two (ct ++ [pad] ++ List.replicate 9 zero ++ [stop] ++ List.replicate 8 zero ++ [zero, zero, o₃])
  let s₀ ← cellsW b (aOut + 253) 9
  let s₁ ← cellsW b (aOut + 264) 9
  let from_ ← constW 207#64
  let bytes ← constW 264#64
  let hot ← constW 0x8000#64
  let kb ← constW cBall
  let e ← callW kb from_ bytes (s₀.take 1 ++ List.replicate 8 zero ++ [zero, zero, zero, hot] ++ ((s₀.drop 1).take 16 ++ s₁.take 17))
  let e' ← consReadW e.toConsPtr
  let pos ← readD e'.1
  let neg ← readD e'.2
  let c ← ptr (aPoly + 5760)
  let m ← constW 128#64
  let kc ← constW cChal
  let _ ← callW kc c m (pos.wires ++ neg.wires)
  -- The matrix, the transforms, the rows.
  let rho ← cellsW b aKey 2
  let o₄ ← ptr (aOut + 275)
  let a ← ptr aMatrix
  let c30 ← constW 30#64
  let ke ← constW cExpand
  let _ ← callW ke o₄ a (rho ++ [zero, zero, c30])
  let p ← ptr aPoly
  let c18 ← constW 18#64
  let kn ← constW cNtts
  let _ ← callW kn p c18 [roots]
  let k ← ptr (aKey + 2)
  let t ← ptr (aPoly + 6912)
  let hp ← ptr aHints
  let g ← ptr aHalves
  let w' ← ptr (aW1 + 4)
  let zh ← ptr (aPoly + 1024)
  let six ← constW 6#64
  let kr ← constW cRow
  let n ← callW kr k six [t, hp, g, w', a, zh, zero]
  let most ← constW 56#64
  requireLtW n most
  pure zero
where
  joinW (x y : W .u64) : SemM (W .u64) := do
    let a ← shrW x 32
    let b ← shlW y 32
    a ^w b

def spongeSrcAt (id : Nat) (name : String) : SemSrc :=
  SemM.regionC id name 1 28 (spongeProgAt (BitVec.ofNat 64 id))

def spongeSrc : SemSrc := spongeSrcAt 1 "mldsa_sponge"

example : spongeSrc = SemM.regionC 1 "mldsa_sponge" 1 28 spongeProg := rfl
def zetaSrc : SemSrc := SemM.regionC 2 "mldsa_zeta" 1 1 zetaProg
def nttSrc : SemSrc := SemM.regionC 3 "mldsa_ntt" 1 3 nttProg
def nttsSrc : SemSrc := SemM.regionC 4 "mldsa_ntts" 1 1 nttsProg
def rangeSrc : SemSrc := SemM.regionC 5 "mldsa_range" 1 0 rangeProg
def chalSrc : SemSrc := SemM.regionC 6 "mldsa_chal" 1 8 chalProg
def unpackSrc : SemSrc := SemM.regionC 7 "mldsa_unpack" 1 2 unpackProg
def fieldSrc : SemSrc := SemM.regionC 8 "mldsa_field" 1 10 fieldProg
def expandSrc : SemSrc := SemM.regionC 9 "mldsa_expand" 1 7 expandProg
def blockSrc : SemSrc := SemM.regionC 10 "mldsa_block" 1 2 blockProg
def rejectSrc : SemSrc := SemM.regionC 11 "mldsa_reject" 1 22 rejectProg
def ballSrc : SemSrc := SemM.regionC 12 "mldsa_ball" 1 46 ballProg
def hintSrc : SemSrc := SemM.regionC 13 "mldsa_hint" 1 6 hintProg
def rowSrc : SemSrc := SemM.regionC 14 "mldsa_row" 1 7 rowProg
def multSrc : SemSrc := SemM.regionC 15 "mldsa_mult" 1 5 multProg
def sigSrc : SemSrc := SemM.regionC 16 "mldsa_sig" 1 8 sigProg

/-- The regions `1` to `16` of a book that checks signatures. -/
def mldsaSrcs : List SemSrc :=
  [spongeSrc, zetaSrc, nttSrc, nttsSrc, rangeSrc, chalSrc, unpackSrc, fieldSrc, expandSrc, blockSrc, rejectSrc, ballSrc, hintSrc, rowSrc, multSrc, sigSrc]

end PanZk.Zkvm.MlDsaBook
