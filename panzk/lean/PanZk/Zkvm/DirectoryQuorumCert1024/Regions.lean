-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Program

/-!
# The certificate's check as regions of a book

One signature of the committee (`PanZk.Zkvm.QuorumCert.certVerify` for the scheme of `Concrete`) in twelve
regions, `20` to `31`, beside the two they call as they are: `17`, the edit child's sponge of twelve rounds
(`DirectoryEditChild.ts12SpongeSrc`), and `12`, `SampleInBall` (`MlDsaBook.ballSrc`). The prover lays the
key, the signature and what the check needs in the memory, and the regions check them. `q` is
`2^56 - 2^35 + 2^30 + 1`.

A polynomial that is transformed is 128 cells, cell `i` holding the coefficients `i` and `i + 128`, with
its eight layers after it (1,152 cells), as `MlDsaBook` lays one. What is hashed lies in order, two words
a cell: the key's `b̂` and the matrix as the stream gives it (272 words a polynomial), and `w`.

A book that L1 checks has no products of its own, so a product modulo `q` is 56 or 57 steps of doubling
and adding (`hornerW`), reduced every sixth step by `2^56 = 2^35 - 2^30 - 1` (`fold56W`). A step's sum
stays below `2^64` when the multiplicand is below `2^57`: `64 (2^56 + 2^43) + 63 (2^57 - 1) < 2^64`.

| Region | A lane |
|---|---|
| `20 zeta` | one of the 256 roots, from one before it; the first is 1; each below `q` |
| `21 ntt` | a butterfly of a layer |
| `22 ntts` | a polynomial's transform |
| `23 range` | eight words below a bound |
| `24 mult` | a product of a row's equation, `Σ_s Â_{r,s} ẑ_s = v̂_r + t_r` at one coefficient |
| `25 prod` | a product of two transformed polynomials at one coefficient, against a third |
| `26 expand` | a polynomial of `Â`: its stream of sixteen blocks |
| `27 norm` | two coefficients: below `q`, their magnitudes below a bound, and the squares summed |
| `28 wsum` | two coefficients of `w = v + z'` |
| `29 chal` | two coefficients of the challenge and of its conjugate, from the two masks; the weight |
| `30 sig` | the certificate: the key's digest, the message, and all of the above |
| `31 block` | a block of `Â`'s stream: seventeen candidates of 56 bits, each below `q` |

The programs are those of `MlDsaBook.Program` where the two schemes agree in shape (`zeta`, `ntt`,
`ntts`, `chal`); `MlDsaBook`'s have `8380417` and its reduction in their rows, so they are written here
over `q` and are not instances of them. The pieces that mention no modulus are imported.
-/

namespace PanZk.Zkvm.QuorumCertBook

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word DW dwAt readD allocD sameD)
open PanZk.Zkvm.MlDsaBook (cellsW sameL fromW lowW shiftL timesW loopW carried factorW signW)

set_option autoImplicit false

/-! ## Constants -/

/-- `q`. -/
def qcW : Word := 72057560751931393#64
/-- `(q - 1) / 2`: a coefficient above it is negative. -/
def halfQW : Word := 36028780375965696#64
def twoQW : Word := 144115121503862786#64
def eighteenQW : Word := 1297036093534765074#64
def nineteenQW : Word := 1369093654286696467#64

/-- The tags, sixteen bytes each, as two words. -/
def tagA0 : Word := 0x2f47495351475244#64
def tagA1 : Word := 0x31762f41#64
def tagBall1 : Word := 0x31762f4c4c4142#64
def tagVk1 : Word := 0x31762f4b56#64
def tagC1 : Word := 0x31762f43#64

/-- The edit child's sponge of twelve rounds, and `SampleInBall`. -/
def cTs12 : Word := 17#64
def cBall : Word := 12#64

def cZeta : Word := 20#64
def cNtt : Word := 21#64
def cNtts : Word := 22#64
def cRange : Word := 23#64
def cMult : Word := 24#64
def cProd : Word := 25#64
def cExpand : Word := 26#64
def cNorm : Word := 27#64
def cWsum : Word := 28#64
def cChal : Word := 29#64
def cSig : Word := 30#64
def cBlock : Word := 31#64

/-! ## Pieces -/

/-- `x` modulo `q` once: the part of `x` above 56 bits comes down 35 places up, less 30 places up, less
itself. Below `2^56 + 2^43` for any word, so below `2 q`. -/
def fold56W (x : W .u64) : SemM (W .u64) := do
  let hi ← shrW x 56
  let up ← shlW hi 56
  let lo ← x ^w up
  let a ← shlW hi 35
  let b ← shlW hi 30
  let s ← lo +w a
  let t ← s -w b
  t -w hi

/-- `acc 2^n + (a mod 2^n) v` modulo `q`, by the bits of `a` from the `n`th down, reduced after the
bits whose place is a multiple of six. -/
def hornerW (a v : W .u64) : Nat → W .u64 → SemM (W .u64)
  | 0, acc => pure acc
  | n + 1, acc => do
    let s ← shrW a (UInt8.ofNat n)
    let m ← bit0W s
    let d ← shlW acc 1
    let t ← d +w v
    let x ← muxW m t d
    let y ← if n % 6 = 0 then fold56W x else pure x
    hornerW a v n y

/-- `0` or `q`. -/
def zeroModW (zero qc r : W .u64) : SemM (W .mask) := do
  let none_ ← r === zero
  let once ← r === qc
  none_ ||w once

/-! ## Regions -/

/-- By the place of its bit in `h`: `psi^(128 / h)`. -/
def factors56 : List (Nat × Word) :=
  [(0, 29405106274107139#64), (1, 10121745208262018#64), (2, 50798108973037284#64),
   (3, 4837374990290313#64), (4, 4110419124543547#64), (5, 14767239558307979#64),
   (6, 9756870722742419#64), (7, 27052943967158448#64)]

/-- `20`: the root numbered `arg1 + h`, from the one numbered `arg1 < h`; it is below `q`. The table at
`arg0` has the roots `i` and `i + 128` in its cell `i`, and its first is `1`. Carried: `h`, from 128
down to 1. -/
def zetaProg : SemM (W .u64) := do
  let z ← arg0W
  let r ← arg1W
  let h ← carryInW 0
  let zero ← constW 0#64
  let one ← constW 1#64
  let top ← constW 128#64
  let qc ← constW qcW
  let first ← h === top
  let a ← z +w r
  let c ← consReadW a.toConsPtr
  let g ← factorW h factors56 zero
  let t ← hornerW g c.1 56 zero
  let later ← ~w first
  let b ← a +w h
  let d ← withGuard later (consReadW b.toConsPtr)
  let x ← muxW first c.2 d.1
  requireLtW x qc
  let e ← t -w x
  let ok ← zeroModW zero qc e
  requireW ok
  let r₀ ← r === zero
  let init ← first &&w r₀
  withGuard init (requireEqW c.1 one)
  let r₁ ← r +w one
  let wrap ← r₁ === h
  let r' ← muxW wrap zero r₁
  let h₁ ← shrW h 1
  let h' ← muxW wrap h₁ h
  let more ← neZeroW h'
  loopW cZeta more z r' [h'] zero

/-- `21`: the butterfly `i` of the layer `h = 2^l`, of the cell `arg0`. Its results are the places `2 i`
and `2 i + 1` of the next layer: the cell `arg1` and the one after it, whose first words are for
`i < 64`. Carried: the roots, `i`, `h`. A layer adds less than `2 q` to a coefficient. -/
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
  let v ← fold56W x.2
  let t ← hornerW w v 56 zero
  let s ← x.1 +w t
  let u ← addKW x.1 twoQW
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

/-- `22`: `arg1` polynomials left, each with its eight layers after it, from `arg0`. Carried: the roots,
and how far one polynomial is from the next. -/
def nttsProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let z ← carryInW 0
  let stride ← carryInW 1
  let zero ← constW 0#64
  let one ← constW 1#64
  let o ← addKW p 128#64
  let kn ← constW cNtt
  let _ ← callW kn p o [z, zero, one]
  let p' ← p +w stride
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cNtts more p' n' [z, stride] zero

/-- Each of the words is below `bound`. -/
def belowL (bound : W .u64) : List (W .u64) → SemM Unit
  | x :: l => do
    requireLtW x bound
    belowL bound l
  | [] => pure ()

/-- `23`: `arg1` times eight words from `arg0` on, each below the carried bound. -/
def rangeProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let bound ← carryInW 0
  let zero ← constW 0#64
  let one ← constW 1#64
  let c ← cellsW p 0 4
  belowL bound c
  let p' ← addKW p 4#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cRange more p' n' [bound] zero

/-- `24`: a product of a row's equation, `Σ_s Â_{r,s} ẑ_s = v̂_r + t_r` modulo `q`: of one coefficient
after another, the first word of a transformed cell and then the second, eleven products each. `arg0`:
the row's part of the matrix, whose polynomials lie in order 136 cells apart; `arg1` cells are left.
Carried: the cells of `ẑ_0`, with the others 1,280 apart; those of `v̂_r`; those of `t_r`; which
product; which word; the sum so far; the cell's number. The matrix's word is taken at 56 bits. -/
def multProg : SemM (W .u64) := do
  let a ← arg0W
  let n ← arg1W
  let zh ← carryInW 0
  let vh ← carryInW 1
  let th ← carryInW 2
  let j ← carryInW 3
  let half ← carryInW 4 .mask
  let acc ← carryInW 5
  let i ← carryInW 6
  let zero ← constW 0#64
  let one ← constW 1#64
  let qc ← constW qcW
  let ten ← constW 10#64
  let last ← j === ten
  let i₁ ← shrW i 1
  let odd ← bit0W i
  let c64 ← constW 64#64
  let up ← muxW half c64 zero
  let off ← i₁ +w up
  let j₇ ← shlW j 7
  let j₃ ← shlW j 3
  let ja ← j₇ +w j₃
  let a₁ ← a +w ja
  let pm ← a₁ +w off
  let j₁₀ ← shlW j 10
  let j₈ ← shlW j 8
  let jz ← j₁₀ +w j₈
  let z₁ ← zh +w jz
  let pz ← z₁ +w i
  let c ← consReadW pm.toConsPtr
  let d ← consReadW pz.toConsPtr
  let x ← muxW odd c.2 c.1
  let v ← muxW half d.2 d.1
  let v' ← fold56W v
  let y ← hornerW x v' 56 zero
  let sum ← acc +w y
  withGuard last (do
    let pv ← vh +w i
    let rv ← consReadW pv.toConsPtr
    let wv ← muxW half rv.2 rv.1
    let pt ← th +w i
    let rt ← consReadW pt.toConsPtr
    let wt ← muxW half rt.2 rt.1
    let k18 ← constW eighteenQW
    requireLtW wv k18
    requireLtW wt qc
    let g ← addKW sum nineteenQW
    let g₁ ← g -w wv
    let g₂ ← g₁ -w wt
    let r ← fold56W g₂
    let ok ← zeroModW zero qc r
    requireW ok)
  let j₁ ← j +w one
  let j' ← muxW last zero j₁
  let half' ← half ^w last
  let acc' ← muxW last zero sum
  let both ← last &&w half
  let step ← muxW both one zero
  let i' ← i +w step
  let n' ← n -w step
  let more ← neZeroW n'
  loopW cMult more a n' [zh, vh, th, j', ⟨half'.id⟩, acc', i'] zero

/-- `25`: `T = X Y` modulo `q` at one coefficient, the first word of a cell and then the second, with
`T` below `18 q`. `arg0`: the cells of `X`, transformed; `arg1` cells are left. Carried: the cells of
`Y`; those of `T`, laid as a transform is; whether `Y` lies in order (the key's `b̂`) or as a transform
is; the cell's number; which word. -/
def prodProg : SemM (W .u64) := do
  let x ← arg0W
  let n ← arg1W
  let y ← carryInW 0
  let t ← carryInW 1
  let ord ← carryInW 2 .mask
  let i ← carryInW 3
  let half ← carryInW 4 .mask
  let zero ← constW 0#64
  let one ← constW 1#64
  let qc ← constW qcW
  let c64 ← constW 64#64
  let px ← x +w i
  let cx ← consReadW px.toConsPtr
  let wx ← muxW half cx.2 cx.1
  let i₁ ← shrW i 1
  let odd ← bit0W i
  let up ← muxW half c64 zero
  let off ← i₁ +w up
  let at_ ← muxW ord off i
  let py ← y +w at_
  let cy ← consReadW py.toConsPtr
  let ws ← muxW odd cy.2 cy.1
  let wn ← muxW half cy.2 cy.1
  let wy ← muxW ord ws wn
  let pt ← t +w i
  let ct ← consReadW pt.toConsPtr
  let wt ← muxW half ct.2 ct.1
  let k18 ← constW eighteenQW
  requireLtW wt k18
  let x' ← fold56W wx
  let y' ← fold56W wy
  let p ← hornerW x' y' 57 zero
  let g ← addKW p eighteenQW
  let g₁ ← g -w wt
  let r ← fold56W g₁
  let ok ← zeroModW zero qc r
  requireW ok
  let half' ← ~w half
  let step ← muxW half one zero
  let i' ← i +w step
  let n' ← n -w step
  let more ← neZeroW n'
  loopW cProd more x n' [y, t, ⟨ord.id⟩, i', ⟨half'.id⟩] zero

/-- `26`: the stream of the polynomial `(r, s)` of `Â`, sixteen blocks, squeezed to `arg0`; `arg1`
polynomials are left. The seed's one block is the sponge's first state, and the sponge takes sixteen
blocks of zeros. Carried: `rho`; where the zeros are; the row; the column. -/
def expandProg : SemM (W .u64) := do
  let o ← arg0W
  let n ← arg1W
  let zb ← carryInW 4
  let r ← carryInW 5
  let s ← carryInW 6
  let zero ← constW 0#64
  let one ← constW 1#64
  let t₀ ← constW tagA0
  let t₁ ← constW tagA1
  let pad ← constW 0x1F#64
  let stop ← constW 0x8000000000000000#64
  let r₈ ← shlW r 8
  let idx ← s ^w r₈
  let c16 ← constW 16#64
  let ks ← constW cTs12
  let _ ← callW ks zb c16 ([t₀, t₁] ++ carried 0 4 ++ [idx, pad] ++ List.replicate 8 zero ++ [stop] ++
    List.replicate 8 zero ++ [zero, o])
  let s₁ ← s +w one
  let width ← constW 11#64
  let wrap ← s₁ === width
  let s' ← muxW wrap zero s₁
  let r₁ ← r +w one
  let r' ← muxW wrap r₁ r
  let o' ← addKW o 176#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cExpand more o' n' (carried 0 4 ++ [zb, r', s']) zero

/-- The matrix's words are the stream's at 56 bits, and below `q`. -/
def candL (qc : W .u64) : List (W .u64) → List (W .u64) → SemM Unit
  | s :: ss, x :: xs => do
    let lo ← lowW 56 s
    requireEqW x lo
    requireLtW x qc
    candL qc ss xs
  | _, _ => pure ()

/-- `31`: the seventeen candidates of the block squeezed to `arg0`, of `arg1` blocks that are left.
Carried: where they lie in the matrix, and whether from the second word of that cell. -/
def blockProg : SemM (W .u64) := do
  let o ← arg0W
  let n ← arg1W
  let a ← carryInW 0
  let half ← carryInW 1 .mask
  let zero ← constW 0#64
  let one ← constW 1#64
  let qc ← constW qcW
  let out ← cellsW o 0 9
  let m ← cellsW a 0 9
  let w ← fromW half m 17
  candL qc (out.take 17) w
  let up ← muxW half one zero
  let a₁ ← addKW a 8#64
  let a' ← a₁ +w up
  let half' ← ~w half
  let o' ← addKW o 11#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cBlock more o' n' [a', ⟨half'.id⟩] zero

/-- `x` is below `q`; its magnitude nearest zero is below `bound` and below `2^52`; the square of the
magnitude `hi 2^26 + lo` as `lo lo`, `lo hi`, `hi hi`. -/
def sqW (zero qc hq lim bound x : W .u64) : SemM (W .u64 × W .u64 × W .u64) := do
  requireLtW x qc
  let big ← hq <w x
  let m ← qc -w x
  let a ← muxW big m x
  requireLtW a bound
  requireLtW a lim
  let hi ← shrW a 26
  let lo ← lowW 26 a
  let p₀ ← timesW lo lo 0 26 zero
  let p₁ ← timesW lo hi 0 26 zero
  let p₂ ← timesW hi hi 0 26 zero
  pure (p₀, p₁, p₂)

/-- `27`: the two coefficients of the cell `arg0`, of `arg1` cells that are left; after a polynomial's
128 cells the next is 1,280 on. Carried: the sum of the squares so far as
`s₂ 2^52 + s₁ 2^27 + s₀` with `s₀ < 2^52`, `s₁ < 2^25`; the cell's number; the bound of a magnitude; the
bound of the sum, two words. The last lane requires the sum at or below its bound. -/
def normProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let s₀ ← carryInW 0
  let s₁ ← carryInW 1
  let s₂ ← carryInW 2
  let i ← carryInW 3
  let bound ← carryInW 4
  let capLo ← carryInW 5
  let capHi ← carryInW 6
  let zero ← constW 0#64
  let one ← constW 1#64
  let qc ← constW qcW
  let hq ← constW halfQW
  let lim ← constW 4503599627370496#64
  let c ← consReadW p.toConsPtr
  let a ← sqW zero qc hq lim bound c.1
  let b ← sqW zero qc hq lim bound c.2
  let t₀ ← s₀ +w a.1
  let t₀' ← t₀ +w b.1
  let t₁ ← s₁ +w a.2.1
  let t₁' ← t₁ +w b.2.1
  let t₂ ← s₂ +w a.2.2
  let t₂' ← t₂ +w b.2.2
  let c₀ ← shrW t₀' 52
  let r₀ ← lowW 52 t₀'
  let c₁ ← shrW t₁' 25
  let r₁ ← lowW 25 t₁'
  let u ← t₂' +w c₀
  let u' ← u +w c₁
  let room ← constW 0x4000000000000000#64
  requireLtW u' room
  let r₁s ← shlW r₁ 27
  let low ← r₀ +w r₁s
  let cl ← shrW low 52
  let l ← lowW 52 low
  let top ← u' +w cl
  let hi ← shrW top 12
  let ts ← shlW top 52
  let lo ← ts +w l
  let below ← hi <w capHi
  let same ← hi === capHi
  let le ← lo <=w capLo
  let both ← same &&w le
  let ok ← below ||w both
  let i₁ ← i +w one
  let c128 ← constW 128#64
  let wrap ← i₁ === c128
  let i' ← muxW wrap zero i₁
  let skip ← constW 1153#64
  let step ← muxW wrap skip one
  let p' ← p +w step
  let n' ← n -w one
  let more ← neZeroW n'
  let done ← ~w more
  withGuard done (requireW ok)
  loopW cNorm more p' n' [r₀, r₁, u', i', bound, capLo, capHi] zero

/-- `w = v + z` modulo `q`, all three below `q`. -/
def sumIsW (zero qc v z w : W .u64) : SemM Unit := do
  requireLtW v qc
  requireLtW z qc
  requireLtW w qc
  let d ← v +w z
  let e ← d -w w
  let ok ← zeroModW zero qc e
  requireW ok

/-- `28`: the two coefficients of `z'` in the cell `arg0`, with those of `v` 128 cells after it, give
those of `w` where it is hashed, in order: the words `i` and `i + 128` of its row. `arg1` cells are
left; after a row's 128 cells the next is 1,280 on. Carried: the row of `w`; the cell's number. -/
def wsumProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let wb ← carryInW 0
  let i ← carryInW 1
  let zero ← constW 0#64
  let one ← constW 1#64
  let qc ← constW qcW
  let zc ← consReadW p.toConsPtr
  let pv ← addKW p 128#64
  let vc ← consReadW pv.toConsPtr
  let i₁ ← shrW i 1
  let odd ← bit0W i
  let pw ← wb +w i₁
  let wl ← consReadW pw.toConsPtr
  let pw₂ ← addKW pw 64#64
  let wh ← consReadW pw₂.toConsPtr
  let w₁ ← muxW odd wl.2 wl.1
  let w₂ ← muxW odd wh.2 wh.1
  sumIsW zero qc vc.1 zc.1 w₁
  sumIsW zero qc vc.2 zc.2 w₂
  let i₂ ← i +w one
  let c128 ← constW 128#64
  let wrap ← i₂ === c128
  let i' ← muxW wrap zero i₂
  let skip ← constW 1153#64
  let step ← muxW wrap skip one
  let p' ← p +w step
  let wstep ← muxW wrap c128 zero
  let wb' ← wb +w wstep
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cWsum more p' n' [wb', i'] zero

/-- `29`: `arg1` cells of the challenge from `arg0` on, and the cells of its conjugate
`c*(X) = c(1/X)`: the cell `128 - i` of `c*` is minus the cell `i` of `c` with its words changed
about, and the first cell keeps its first word. Carried: the masks of its ones and of its minus ones,
without the bits that were read; where `c*` is; how many coefficients are not zero, which is 32 at the
end. -/
def chalProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let cs ← carryInW 8
  let cnt ← carryInW 9
  let zero ← constW 0#64
  let one ← constW 1#64
  let minus ← constW 72057560751931392#64
  let c128 ← constW 128#64
  let c ← consReadW p.toConsPtr
  let a ← signW one minus zero ⟨2⟩ ⟨6⟩
  let b ← signW one minus zero ⟨4⟩ ⟨8⟩
  requireEqW c.1 a
  requireEqW c.2 b
  let na ← signW one minus zero ⟨6⟩ ⟨2⟩
  let nb ← signW one minus zero ⟨8⟩ ⟨4⟩
  let first ← n === c128
  let pn ← cs +w n
  let p₂ ← muxW first cs pn
  let d ← consReadW p₂.toConsPtr
  let d₁ ← muxW first a nb
  let d₂ ← muxW first nb na
  requireEqW d.1 d₁
  requireEqW d.2 d₂
  let ma ← neZeroW a
  let mb ← neZeroW b
  let ua ← muxW ma one zero
  let ub ← muxW mb one zero
  let k₁ ← cnt +w ua
  let cnt' ← k₁ +w ub
  let p₀ ← shiftL 1 (carried 0 2)
  let p₁ ← shiftL 1 (carried 2 2)
  let n₀ ← shiftL 1 (carried 4 2)
  let n₁ ← shiftL 1 (carried 6 2)
  let p' ← addKW p 1#64
  let n' ← n -w one
  let more ← neZeroW n'
  let done ← ~w more
  let c32 ← constW 32#64
  withGuard done (requireEqW cnt' c32)
  loopW cChal more p' n' (p₀ ++ p₁ ++ (n₀ ++ n₁) ++ [cs, cnt']) zero

/-! ### Where a certificate's arrays are, in cells from its first -/

/-- What the key's digest is the hash of: the tag, `rho`, `beta²`, `b̂` in order, and the padding. -/
def aVk : Nat := 0
/-- What the challenge is the hash of: the tag, the key's digest, `pool`, `ctr`, the message, `w` in
order, and the padding. -/
def aCh : Nat := 1420
/-- Sixteen blocks of zeros. -/
def aZero : Nat := 2840
/-- Twenty-two places of 1,280 cells. Place `s < 11`: `z_s` with its layers, then `t_s = ĉ b̂_s`.
Place `11 + r`: `z'_r`, then `v_r` with its layers. -/
def aPoly : Nat := 2976
/-- The challenge, its conjugate and `e = (c c*)^4`, each with its layers. -/
def aC : Nat := 31136
def aCs : Nat := 32288
def aE : Nat := 33440
/-- `ĉ ĉ*` and its square, transformed. -/
def aF : Nat := 34592
def aG : Nat := 34720
/-- `Â` as its stream gives it, 136 cells a polynomial. -/
def aMatrix : Nat := 34848
/-- What the sponges give: `Â`'s streams, the key's digest, the challenge's seed, the challenge's bytes. -/
def aOutA : Nat := 51304
def aOutVk : Nat := 72600
def aOutCh : Nat := 74437
def aOutBall : Nat := 76274
/-- How many cells a certificate has. -/
def certCells : Nat := 76296

/-- The rows from `r` on, `k` of them: `t_r = ĉ b̂_r`, and the row's equation. -/
def rowsW (b zh chat kp km yes zero c128 : W .u64) : Nat → Nat → SemM Unit
  | _, 0 => pure ()
  | r, k + 1 => do
    let bh ← addKW b (BitVec.ofNat 64 (aVk + 4 + 128 * r))
    let th ← addKW b (BitVec.ofNat 64 (aPoly + 1280 * r + 1152))
    let _ ← callW kp chat c128 [bh, th, yes, zero, zero]
    let ar ← addKW b (BitVec.ofNat 64 (aMatrix + 1496 * r))
    let vh ← addKW b (BitVec.ofNat 64 (aPoly + 1280 * (11 + r) + 1152))
    let _ ← callW km ar c128 [zh, vh, th, zero, zero, zero, zero]
    rowsW b zh chat kp km yes zero c128 (r + 1) k

/-- `30`: the certificate at `arg0`, with the table of roots at `arg1`, is a signature of the message
`d` by the key whose digest is `dig`. Carried: `dig`, `d`, four words each. -/
def sigProg : SemM (W .u64) := do
  let b ← arg0W
  let roots ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let yes ← constW 0xFFFFFFFFFFFFFFFF#64
  let pad ← constW 0x1F#64
  let stop ← constW 0x8000000000000000#64
  let qc ← constW qcW
  let c128 ← constW 128#64
  let c167 ← constW 167#64
  let ks ← constW cTs12
  let kr ← constW cRange
  let z25 := List.replicate 25 zero
  let ptr := fun k => addKW b (BitVec.ofNat 64 k)
  -- The roots, and the zeros.
  let kz ← constW cZeta
  let _ ← callW kz roots zero [c128]
  let zb ← ptr aZero
  let c34 ← constW 34#64
  let _ ← callW kr zb c34 [one]
  -- The key: its tag, its padding, its digest; `b̂` below `q`.
  let head ← cellsW b aVk 4
  let tg ← constW tagA0
  let tv ← constW tagVk1
  sameL (head.take 2) [tg, tv]
  let tail ← cellsW b (aVk + 1412) 8
  sameL (tail.take 15) (pad :: (List.replicate 13 zero ++ [stop]))
  let vk ← ptr aVk
  let o₀ ← ptr aOutVk
  let _ ← callW ks vk c167 (z25 ++ [zero, o₀])
  let dg ← cellsW b (aOutVk + 1826) 2
  sameL (carried 0 4) dg
  let bh ← ptr (aVk + 4)
  let c352 ← constW 352#64
  let _ ← callW kr bh c352 [qc]
  -- The matrix.
  let oa ← ptr aOutA
  let c121 ← constW 121#64
  let ke ← constW cExpand
  let _ ← callW ke oa c121 ((head.drop 2).take 4 ++ [zb, zero, zero])
  let am ← ptr aMatrix
  let c1936 ← constW 1936#64
  let kb ← constW cBlock
  let _ ← callW kb oa c1936 [am, zero]
  -- `z` and `z'`: below `q`, within `2^52 - 1`, and their squares within `beta²`.
  let pz ← ptr aPoly
  let c2816 ← constW 2816#64
  let lim ← constW 4503599627370496#64
  let kn ← constW cNorm
  let _ ← callW kn pz c2816 ([zero, zero, zero, zero, lim] ++ (head.drop 6).take 2)
  -- What the challenge is the hash of, and its hash.
  let hd ← cellsW b aCh 6
  let tc ← constW tagC1
  sameL (hd.take 2) [tg, tc]
  sameL ((hd.drop 2).take 4) (carried 0 4)
  sameL ((hd.drop 8).take 4) (carried 4 4)
  let tl ← cellsW b (aCh + 1414) 6
  sameL (tl.take 11) (pad :: (List.replicate 9 zero ++ [stop]))
  let ch ← ptr aCh
  let o₁ ← ptr aOutCh
  let _ ← callW ks ch c167 (z25 ++ [zero, o₁])
  let ct ← cellsW b (aOutCh + 1826) 2
  -- The challenge of that hash, and its conjugate.
  let tb ← constW tagBall1
  let o₂ ← ptr aOutBall
  let two ← constW 2#64
  let _ ← callW ks zb two ([tg, tb] ++ ct ++ [pad] ++ List.replicate 9 zero ++ [stop] ++
    List.replicate 8 zero ++ [zero, o₂])
  let s₀ ← cellsW b aOutBall 9
  let s₁ ← cellsW b (aOutBall + 11) 9
  let from_ ← constW 224#64
  let bytes ← constW 264#64
  let hot ← constW 0x100000000#64
  let kball ← constW cBall
  let e ← callW kball from_ bytes (s₀.take 1 ++ List.replicate 8 zero ++ [zero, zero, zero, hot] ++
    ((s₀.drop 1).take 16 ++ s₁.take 17))
  let e' ← consReadW e.toConsPtr
  let pos ← readD e'.1
  let neg ← readD e'.2
  let c ← ptr aC
  let cs ← ptr aCs
  let kc ← constW cChal
  let _ ← callW kc c c128 (pos.wires ++ neg.wires ++ [cs, zero])
  -- The transforms: `z`, `v`, and `c`, `c*`, `e`.
  let c1280 ← constW 1280#64
  let c1152 ← constW 1152#64
  let c11 ← constW 11#64
  let c3 ← constW 3#64
  let knt ← constW cNtts
  let _ ← callW knt pz c11 [roots, c1280]
  let pv ← ptr (aPoly + 14208)
  let _ ← callW knt pv c11 [roots, c1280]
  let _ ← callW knt c c3 [roots, c1152]
  -- `w = v + z'`, where it is hashed.
  let pz' ← ptr (aPoly + 14080)
  let wb ← ptr (aCh + 6)
  let c1408 ← constW 1408#64
  let kw ← constW cWsum
  let _ ← callW kw pz' c1408 [wb, zero]
  -- The cap: `e = (c c*)^4`, within `2^28`, its squares within `2^56`.
  let chat ← ptr (aC + 1024)
  let cshat ← ptr (aCs + 1024)
  let ehat ← ptr (aE + 1024)
  let f ← ptr aF
  let g ← ptr aG
  let kp ← constW cProd
  let _ ← callW kp chat c128 [cshat, f, zero, zero, zero]
  let _ ← callW kp f c128 [f, g, zero, zero, zero]
  let _ ← callW kp g c128 [g, ehat, zero, zero, zero]
  let pe ← ptr aE
  let e28 ← constW 268435457#64
  let cap ← constW 72057594037927936#64
  let _ ← callW kn pe c128 [zero, zero, zero, zero, e28, cap, zero]
  -- The rows.
  let zh ← ptr (aPoly + 1024)
  let km ← constW cMult
  rowsW b zh chat kp km yes zero c128 0 11
  pure zero

def zetaSrc : SemSrc := SemM.regionC 20 "cert_zeta" 1 1 zetaProg
def nttSrc : SemSrc := SemM.regionC 21 "cert_ntt" 1 3 nttProg
def nttsSrc : SemSrc := SemM.regionC 22 "cert_ntts" 1 2 nttsProg
def rangeSrc : SemSrc := SemM.regionC 23 "cert_range" 1 1 rangeProg
def multSrc : SemSrc := SemM.regionC 24 "cert_mult" 1 7 multProg
def prodSrc : SemSrc := SemM.regionC 25 "cert_prod" 1 5 prodProg
def expandSrc : SemSrc := SemM.regionC 26 "cert_expand" 1 7 expandProg
def normSrc : SemSrc := SemM.regionC 27 "cert_norm" 1 7 normProg
def wsumSrc : SemSrc := SemM.regionC 28 "cert_wsum" 1 2 wsumProg
def chalSrc : SemSrc := SemM.regionC 29 "cert_chal" 1 10 chalProg
def sigSrc : SemSrc := SemM.regionC 30 "cert_sig" 1 8 sigProg
def blockSrc : SemSrc := SemM.regionC 31 "cert_block" 1 2 blockProg

/-- The regions `20` to `31` of a book that checks a certificate. The book also holds the regions `17`
and `12` that they call. -/
def certSrcs : List SemSrc :=
  [zetaSrc, nttSrc, nttsSrc, rangeSrc, multSrc, prodSrc, expandSrc, normSrc, wsumSrc, chalSrc, sigSrc,
    blockSrc]

/-! ## How many lanes a certificate takes

A lane's width is `(SemReg.compile src).circuit.numWords`; `DirectoryQuorumCert1024.Widths` prints it for
each region. The lanes are counted from the loops: every certificate takes the same, but for region
`12`, whose lanes are the bytes `SampleInBall` reads. -/

/-- The lanes of each region `20` to `31`, in the order of `certSrcs`, and of region `17`. -/
def certLanes : List (String × Nat) :=
  [("cert_zeta", 255), ("cert_ntt", 25 * 1024), ("cert_ntts", 25), ("cert_range", 34 + 352),
   ("cert_mult", 11 * 128 * 2 * 11), ("cert_prod", 14 * 128 * 2), ("cert_expand", 121),
   ("cert_norm", 22 * 128 + 128), ("cert_wsum", 11 * 128), ("cert_chal", 128), ("cert_sig", 1),
   ("cert_block", 121 * 16), ("dir_ts12_sponge", 167 + 167 + 2 + 121 * 16)]

end PanZk.Zkvm.QuorumCertBook
