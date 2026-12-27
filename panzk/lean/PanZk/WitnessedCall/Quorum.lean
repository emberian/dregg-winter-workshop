-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Program

/-!
# A pqtlsn v2 relayed statement signed by a quorum

Entry arguments are the seat count and threshold. The root commits to all 387 signed
bytes (including server, template, request, response, key commitments and context).
The receiver must reconstruct it from the statement it wants, including the pinned
seat-list digest. Each seat is visited exactly once, using SHA3-256 of its ML-DSA-87
key. All signers see the same 408 bytes of formatted FIPS 204 message at cell 128.

The NTT, sampling, unpacking and rounding lanes are shared with the wallet book.
The wallet's ML-DSA-65 correctness theorem does not cover this specialization.
-/

namespace PanZk.WitnessedCall.Quorum

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book (Word DW dwAt readD allocD hashD)

set_option autoImplicit false

/-- Two padded copies of the 2592-byte key, for SHAKE256 and SHA3-256.
Check equality of the payload in eighteen groups of eighteen words. -/
def copies : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let a ← cellsW p 0 9
  let b ← cellsW p 170 9
  sameL a b
  let q ← addKW p 9#64
  let zero ← constW 0#64
  let one ← constW 1#64
  let left ← n -w one
  let more ← neZeroW left
  loopW 17#64 more q left [] zero

/-- Signature arena in two-word cells. The 24 polynomials are z[7], c, t1[8], w[8].
The permutations at out are SHAKE(pk), SHA3(pk), mu, H(mu,w1), SampleInBall, ExpandA. -/
def msg : Nat := 340
def highs : Nat := 374
def halves : Nat := 452
def poly : Nat := 516
def matrix : Nat := poly + 24 * 1152
def out : Nat := matrix + 56 * 128
def hints : Nat := out + 391 * 11

def signature : SemM (W .u64) := do
  let b ← arg0W
  let roots ← arg1W
  let zero ← constW 0#64
  let yes ← constW 0xFFFFFFFFFFFFFFFF#64
  let pad ← constW 0x1F#64
  let sha ← constW 6#64
  let stop ← constW 0x8000000000000000#64
  let ks ← constW cSponge
  let ptr := fun k => addKW b (BitVec.ofNat 64 k)
  let absorb := fun k n j => do
    let p ← ptr k
    let count ← constW (BitVec.ofNat 64 n)
    let o ← ptr (out + j * 11)
    callW ks p count (List.replicate 25 zero ++ [zero, yes, o])
  let kc ← constW 17#64
  let reps ← constW 18#64
  let _ ← callW kc b reps
  let tail ← cellsW b 162 8
  let tail' ← cellsW b 332 8
  sameL tail (pad :: (List.replicate 14 zero ++ [stop]))
  sameL tail' (sha :: (List.replicate 14 zero ++ [stop]))
  let _ ← absorb 0 20 0
  let _ ← absorb 170 20 20
  let pin ← cellsW b (out + 39 * 11) 2
  sameL (carried 0 4) pin
  let tr ← cellsW b (out + 19 * 11) 4
  let m ← cellsW roots 128 26
  let text ← cellsW b msg 34
  sameL text (tr ++ m.take 51 ++ [pad] ++ List.replicate 7 zero ++ [stop])
  let _ ← absorb msg 4 40
  let mu ← cellsW b (out + 43 * 11) 4
  let mu' ← cellsW b highs 4
  sameL mu mu'
  let last ← cellsW b (highs + 68) 9
  sameL (last.take 17) (pad :: (List.replicate 15 zero ++ [stop]))
  let _ ← absorb highs 9 44
  let ct ← cellsW b (out + 52 * 11) 4
  let o ← ptr (out + 53 * 11)
  let two ← constW 2#64
  let _ ← callW ks zero two (ct ++ [pad] ++ List.replicate 7 zero ++ [stop] ++ List.replicate 8 zero ++ [zero, zero, o])
  let s₀ ← cellsW b (out + 53 * 11) 9
  let s₁ ← cellsW b (out + 54 * 11) 9
  -- Start at 256 - tau = 196, with bit 4 set in the fourth mask word.
  let start ← constW 196#64
  let bytes ← constW 264#64
  let hot ← constW 16#64
  let kb ← constW cBall
  let e ← callW kb start bytes (s₀.take 1 ++ List.replicate 8 zero ++ [zero, zero, zero, hot] ++ ((s₀.drop 1).take 16 ++ s₁.take 17))
  let pair ← consReadW e.toConsPtr
  let pos ← readD pair.1
  let neg ← readD pair.2
  let c ← ptr (poly + 7 * 1152)
  let len ← constW 128#64
  let challenge ← constW cChal
  let _ ← callW challenge c len (pos.wires ++ neg.wires)
  let rho ← cellsW b 0 2
  let streams ← ptr (out + 55 * 11)
  let a ← ptr matrix
  let count ← constW 56#64
  let ke ← constW cExpand
  let _ ← callW ke streams a (rho ++ [zero, zero, count])
  let p ← ptr poly
  let polys ← constW 24#64
  let kn ← constW cNtts
  let _ ← callW kn p polys [roots]
  let k ← ptr 2
  let t ← ptr (poly + 8 * 1152)
  let hp ← ptr hints
  let g ← ptr halves
  let w ← ptr (highs + 4)
  let zh ← ptr (poly + 1024)
  let eight ← constW 8#64
  let kr ← constW cRow
  let n ← callW kr k eight [t, hp, g, w, a, zh, zero]
  let most ← constW 75#64
  requireLeW n most
  pure zero

private def different (x y : DW) : SemM Unit := do
  let a ← x.a ^w y.a
  let b ← x.b ^w y.b
  let c ← x.c ^w y.c
  let d ← x.d ^w y.d
  let e ← a ||w b
  let f ← c ||w d
  let g ← e ||w f
  let nz ← neZeroW g
  requireW nz

/-- A fixed four-slot array matches pqtlsn-wire's MAX_SEATS. Only slots below n
contribute. No two of them can have the same key, even at different indices. -/
private def seats (roots n zero one : W .u64) : Nat → List DW → W .u64 → SemM (List DW × W .u64)
  | 0, seen, count => pure (seen, count)
  | k + 1, seen, count => do
    let i := 3 - k
    let j ← constW (BitVec.ofNat 64 i)
    let used ← j <w n
    let a ← addKW roots (BitVec.ofNat 64 (154 + 2*i))
    let key ← readD a
    let f ← addKW roots (BitVec.ofNat 64 (162 + i))
    let slot ← consReadW f.toConsPtr
    let signed ← neZeroW slot.1
    let on ← used &&w signed
    let sig ← constW cSig
    let _ ← withGuard on (callW sig slot.2 roots key.wires)
    withGuard used (seen.forM (different key))
    let inc ← muxW on one zero
    let next ← count +w inc
    seats roots n zero one k (seen ++ [key]) next

/-- Check the exact Keccak-256 preimage of seat_keys, with one rate block
for up to three pins and two blocks for four. -/
private def checkPins (roots n zero one : W .u64) (pins : List DW) (m : List (W .u64)) : SemM Unit := do
  let domain₀ ← constW 0x732f6e736c747170#64
  let domain₁ ← constW 0x7379656b2d746165#64
  let stop ← constW 0x8000000000000000#64
  let buf ← addKW roots 166#64
  let blocks ← cellsW buf 0 17
  let mut count := one
  for i in [1:5] do
    let j ← constW (BitVec.ofNat 64 i)
    let atN ← j === n
    let size := if i == 4 then 34 else 17
    let head := [domain₀, domain₁] ++ (pins.take i).flatMap DW.wires
    withGuard atN (sameL (blocks.take size) (head ++ [one] ++ List.replicate (size - head.length - 2) zero ++ [stop]))
    if i == 4 then
      let two ← constW 2#64
      count ← muxW atN two one
  let dest ← addKW roots 184#64
  let ks ← constW cSponge
  let yes ← constW 0xFFFFFFFFFFFFFFFF#64
  let _ ← callW ks buf count (List.replicate 25 zero ++ [zero, yes, dest])
  let offset ← count -w one
  let last ← offset === one
  let eleven ← constW 11#64
  let delta ← muxW last eleven zero
  let atHash ← dest +w delta
  let got ← cellsW atHash 0 2
  let expected ← shiftL 24 ((m.drop 34).take 5)
  sameL got (expected.take 4)

def entry : SemM (W .u64) := do
  let n ← arg0W
  let t ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let four ← constW 4#64
  requireLeW one t
  requireLeW t n
  requireLeW n four
  let twice ← t +w t
  requireLtW n twice
  let roots := zero
  let first ← consReadW roots.toConsPtr
  requireEqW first.1 one
  let kz ← constW cZeta
  let top ← constW 128#64
  let _ ← callW kz roots zero [top]
  let m ← cellsW roots 128 26
  -- 00, context length, context, statement tag, version and SharedRelayed.
  let head ← ([0x6e736c7471701300#64, 0x656d65746174732f#64, 0x74717032762f746e#64,
    0x746174732f6e736c#64, 0x0102746e656d65#64] : List Word).mapM constW
  let endHead ← lowW 56 (m.getD 4 zero)
  sameL (m.take 4 ++ [endHead]) head
  let suite ← extractFieldW 8 16 (m.getD 14 zero)
  let chacha ← constW 0x1303#64
  requireEqW suite chacha
  let engine ← extractFieldW 24 8 (m.getD 42 zero)
  requireEqW engine one
  let binding ← extractFieldW 32 8 (m.getD 42 zero)
  requireLeW binding n
  let splitId ← extractFieldW 40 8 (m.getD 42 zero)
  let two ← constW 2#64
  let early ← splitId <=w two
  let five ← constW 5#64
  let later ← splitId -w five
  let late ← later <=w one
  let known ← early ||w late
  requireW known
  let seatsN ← extractFieldW 48 8 (m.getD 42 zero)
  let threshold ← shrW (m.getD 42 zero) 56
  requireEqW seatsN n
  requireEqW threshold t
  requireEqW (m.getD 51 one) zero
  let (pins, total) ← seats roots n zero one 4 [] zero
  requireLeW t total
  checkPins roots n zero one pins m
  let mut acc : DW := ⟨n, t, zero, zero⟩
  for i in [0:13] do
    let p ← addKW roots (BitVec.ofNat 64 (128 + 2*i))
    let x ← readD p
    acc ← hashD acc x
  let h ← allocD acc
  pure h.fromHashPtr

def book : SemBook where
  name := "pqtlsn_quorum"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [SemM.regionC 0 "pqtlsn_quorum" 1 0 entry, spongeSrc, zetaSrc, nttSrc,
    SemM.regionC 4 "ntts87" 1 1 (nttsProg 17#64),
    SemM.regionC 5 "range87" 1 0 (rangeProg 7856250#64 1048335#64),
    chalSrc, unpackSrc, fieldSrc, SemM.regionC 9 "expand87" 1 7 (expandProg 7#64),
    blockSrc, rejectSrc, ballSrc, hintSrc,
    SemM.regionC 14 "row87" 1 7 (rowProg 9216#64 896#64),
    SemM.regionC 15 "mult87" 1 5 (multProg 7#64 9216#64),
    SemM.regionC 16 "sig87" 1 4 signature, SemM.regionC 17 "copies" 1 0 copies]

def emit (dir : String) : IO Unit := do
  IO.FS.writeBinFile s!"{dir}/pqtlsn_quorum.sembook" (encodeSemBook book)

end PanZk.WitnessedCall.Quorum
