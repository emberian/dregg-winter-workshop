-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.Show

/-!
# A leg of an account of private notes, and of the pool that its owners trade with

`CLAIMS_NOTES`, `CLAIMS_NOTES_GO`, `CLAIMS_SPENT` and `CLAIMS_POOL` (`dsig_solana_wire::claim_run::shielded`). What the memory of an account of claims has of a leg is, one after another: the run's own words
(`runLen`), the account of notes before it (`viewLen`), optional scratch cells (`room * 50`), the op with the account's key, and the witness.

`go` carries the leg out on that account: it records the nullifiers into the global dynamic-depth sorted-gap tree (doubling depth in `O(1)` when `next == 2^depth` up to `maxDepth`), adds the notes, and compares the digest with the
commitment after. A call takes as many steps as its units pay for, and what is between two steps is in the account. The proofs of the spends are checked by the verifier's program in accounts of its own, and
`spent` compares what such an account says with the statement that is computed from the op.

What the state means is `PanZk.Pool.GlobalNullifiers`, `Pool5Spend`, `SwapClear`, `SwapPub.Priced` and `PanZk.Zkvm.ProofFission`; that a leg which ends here is a step of those is not proved.
-/

namespace SolanaLift.Shown.Notes
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def fFirst := fAluTo + 1
def fBlake := fFirst
def fOver := fFirst + 1
def fLess := fFirst + 2
def fBranch := fFirst + 3
def fMapRoot := fFirst + 4
-- Slot +5 reserved (former fMapPut) to preserve Vault `fHandlers = 82` / `Stakers.fQuot = 71`.
def fOp := fFirst + 6
def fVk := fFirst + 7
def fDigest := fFirst + 8
-- Slot +9 reserved (former fAdvance).
def fRead := fFirst + 10
-- Slots +11, +12 reserved (former fCover, fOpened).
def fInsert := fFirst + 13
def fSpend := fFirst + 14
def fNote := fFirst + 15
def fAdd := fFirst + 16
def fProduct := fFirst + 17
def fFee := fFirst + 18
def fNode := fFirst + 19

/-! ## The leg in the memory -/

def startDepth := 16
def maxDepth := 40
def quads := 12
def anchors := 256
def slots := 6
def mostNotes := 8
def near := 4096
def spread := 300
def parts := 10000

/-- The run: its stage, the claim's blocks, the lengths of what follows, how much of the witness is used, which part of a stage is next and what of it, the proofs. -/
def rStage := 0
def rOf := 8
def rRoom := 264
def rOp := 272
def rWit := 280
def rUsed := 288
def rPart := 296
def rSub := 304
def rProofs := 312
def rShown := 320
def runLen := 328

/-- The account: its notes' tree, the roots that notes may be spent under, and the global sorted-gap nullifier tree (`depth`, `root`, `next_nf`). -/
def vNext := 0
def vLeft := 8
def vAnchorsN := vLeft + 96 * quads
def vAnchors := vAnchorsN + 8
def vDepth := vAnchors + 32 * (anchors + 1)
def vRoot := vDepth + 8
def vNextNf := vRoot + 56
def viewLen := vNextNf + 8

example : viewLen = 9464 := rfl

/-- The key at the start of an op (`note_out::KEY`): two circuits, the pool, nine words, the verifier's program, the digest that it seals the first circuit under, the tier. -/
def kSpend := 0
def kClear := 50
def kPool := 100
def kAsset := 150
def kSlack := 158
def kFloor := 174
def kEpoch := 182
def kShape := 190
def kVerifier := 222
def kSealed := 254
def kTier := 286
def keyLen := 287
def spentLen := 192
def noteLen := 72
def exitLen := 80

/-! ## Words of the program -/

def q0 := g + 8400
/-- Where the leg is in the memory, and where each of its parts is. -/
def qOff := q0
def qR := q0 + 8
def qV := q0 + 16
def qS := q0 + 24
def qO := q0 + 32
def qW := q0 + 40
def qEnd := q0 + 48
/-- Blocks of the sponge that are paid for, whether there is more to do, and whether a digest was computed. -/
def qPaid := q0 + 56
def qMore := q0 + 64
def qHas := q0 + 72
/-- The op: which, its body, its spends and how many, the notes that it makes, how many. -/
def qKind := q0 + 80
def qBody := q0 + 88
def qSp := q0 + 96
def qNs := q0 + 104
def qN := q0 + 112
def qNotes := q0 + 120
def qKeys := q0 + 128
def qExits := q0 + 136
def qUntil := q0 + 144
def qPay := q0 + 152
def qBack := q0 + 160
def qPass := q0 + 168
def qP := q0 + 176
def qI := q0 + 184
def qJ := q0 + 192
def qK := q0 + 200
def qL := q0 + 208
def qT := q0 + 216
def qU := q0 + 224
def qD := q0 + 232
/-- Digests of 32 bytes. -/
def qDg := q0 + 240
def qScope := q0 + 272
def qBind := q0 + 304
def qSalt := q0 + 336
def qOwed := q0 + 368
def qPl := q0 + 400
def qMo := q0 + 432
/-- Digests of 50 bytes, with room for seven words, whose upper bytes are zero. -/
def qX := q0 + 464
def qNew := q0 + 520
def qRt := q0 + 576
def qA50 := q0 + 632
def qB50 := q0 + 688

def r8 (o : Nat) : E := w8 (at_ qR) o
def v8 (o : Nat) : E := w8 (at_ qV) o
def rp (o : Nat) : E := at_ qR + lit o
def vp (o : Nat) : E := at_ qV + lit o
def kw (o : Nat) : E := w8 (at_ qO) o
def ofBlock_ (i : Nat) : E := rp (rOf + 32 * i)
/-- Words of the run and of the account are written with their place asked for. -/
def setR (o : Nat) (v : E) : Stm := into (at_ qOff) (o + 8) [(.b8, o, v)]
def setV (o : Nat) (v : E) : Stm := setR (runLen + o) v
/-- `n` bytes at the place `at__` of the leg, and words there. -/
def toLeg (at__ : E) (n : Nat) (b : E) : Stm := intoCopy (at_ qOff + at__) n b
def qTo := q0 + 744
def toPlace (at__ : E) (n : Nat) (l : List (MemWidth × Nat × E)) : Stm := put qTo (at_ qOff + at__) ++ into (at_ qTo) n l
def toPlaceCopy (at__ : E) (n : Nat) (b : E) : Stm := put qTo (at_ qOff + at__) ++ intoCopy (at_ qTo) n b

/-! ## BLAKE3 (retained for `SolanaLift.Shown.EscapeAside` trie openings) -/

def bS := q0 + 752
def bCv := bS + 64
def bAt := bS + 96
def bLen := bS + 104
def bFlags := bS + 112
def bMsg := bS + 120

def blakeIv : List UInt32 := [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
def blakeOrder : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8], [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
  [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6], [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4], [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
  [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13]]
def blakeMixes : List (Nat × Nat × Nat × Nat) := [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15), (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]

def turned (r : Reg) (n : Nat) : List Insn := [lsh r 32, mov r0 r, rsh r (.ofNat n), rsh r0 (.ofNat (32 + n)), .alu64Reg .or r r0]
def half4 (d s : Reg) (o : Nat) : Insn := .ldx .b4 d s (.ofNat o)
def putHalf (d s : Reg) (o : Nat) : Insn := .stx .b4 d s (.ofNat o)

def mix (a b c d x y : Nat) : List Insn :=
  let w (i : Nat) : Nat := 4 * i
  [half4 r2 r1 (w a), half4 r3 r1 (w b), half4 r4 r1 (w c), half4 r5 r1 (w d), half4 r6 Asm.r8 (w x), half4 r7 Asm.r8 (w y)] ++
  [add r2 r3, add r2 r6, xor r5 r2] ++ turned r5 16 ++ [add r4 r5, xor r3 r4] ++ turned r3 12 ++
  [add r2 r3, add r2 r7, xor r5 r2] ++ turned r5 8 ++ [add r4 r5, xor r3 r4] ++ turned r3 7 ++
  [putHalf r1 r2 (w a), putHalf r1 r3 (w b), putHalf r1 r4 (w c), putHalf r1 r5 (w d)]

def blakeF : Stm := .raw <|
  [const r1 (.ofNat bS), ld64 Asm.r8 r1 96] ++
  ((List.range 8).flatMap fun i => [half4 r2 r1 (64 + 4 * i), putHalf r1 r2 (4 * i)]) ++
  ((List.range 4).map fun i => .stImm .b4 r1 (.ofNat (32 + 4 * i)) (blakeIv.getD i 0).toInt32) ++
  [.stImm .b8 r1 48 0, half4 r2 r1 104, putHalf r1 r2 56, half4 r2 r1 112, putHalf r1 r2 60] ++
  (blakeOrder.flatMap fun m => blakeMixes.zipIdx.flatMap fun ((a, b, c, d), i) => mix a b c d (m.getD (2 * i) 0) (m.getD (2 * i + 1) 0)) ++
  (List.range 8).flatMap fun i => [half4 r2 r1 (4 * i), half4 r3 r1 (32 + 4 * i), xor r2 r3, putHalf r1 r2 (64 + 4 * i)]

def blakeBlock (i len flags : Nat) : Stm := .all [put bAt (lit (bMsg + 64 * i)), put bLen (lit len), put bFlags (lit flags), .call fBlake]
def blakeStart : Stm := .all <| (List.range 4).map fun i => put (bCv + 8 * i) (.lit ((blakeIv.getD (2 * i) 0).toUInt64 ||| (blakeIv.getD (2 * i + 1) 0).toUInt64 <<< 32))
def blake72 (tag : String) (a b : E) : Stm := .all [
  put bMsg (.lit (word tag)), copy 32 (lit bMsg) a 8, copy 32 (lit bMsg) b 40, zero 56 (lit bMsg) 72, blakeStart, blakeBlock 0 64 1, blakeBlock 1 8 10]
def blake58 (tag : String) (s : Stm) : Stm := .all [zero 56 (lit bMsg) 8, put bMsg (.lit (word tag)), s, blakeStart, blakeBlock 0 58 11]

/-! ## BLAKE3 Trie helpers (`SolanaLift.Shown.EscapeAside`) -/

def mP := q0 + 1000
def mI := q0 + 1008
def mO := q0 + 1016
def mB := q0 + 1024
def mN := q0 + 1032
def mAll := q0 + 1040

def bitOf (p i : E) : E := .bin .and (.bin .rsh (w1 (p + .bin .rsh i 3)) (7 - .bin .and i 7)) 1
def branchF : Stm := .ite (eq (bitOf (at_ mP) (at_ mI)) 1) (blake72 "SSQNODE1" (at_ mO) (lit bCv)) (blake72 "SSQNODE1" (lit bCv) (at_ mO))
def mapRootF : Stm := .all [
  put mI (at_ mAll), .unless (eq (at_ mI) 0) <| .loop (.all [put mI (at_ mI - 1), put mO (at_ mB + .bin .lsh (at_ mI) 5), .call fBranch]) (ne (at_ mI) 0)]
def entry (place value : E) : Stm := blake72 "SSQLEAF1" place value

/-! ## Trees of 50-byte digests -/

def tLeaf := 0x1A
def tNode := 0x1B
/-- The hash of 100 bytes in two halves under a domain, at `lanes`. -/
def two50 (dom : Nat) (a b : E) : Stm := .all [
  clearFrom 12, copy 50 (lit lanes) a, copy 50 (lit lanes) b 50, .st .b1 (lit lanes) 100 (lit dom), .st .b1 (lit lanes) 135 0x80, .call fPermute]
def leaf50 (a b : E) : Stm := two50 tLeaf a b ++ copy 50 (lit qX) (lit lanes)

def hI := q0 + 1176
def hP := q0 + 1184
def hL := q0 + 1192
def hD := q0 + 3400
/-- The root over what is at `qX`, at leaf `hI`, by its `hD` siblings at `hP`, from the lowest. -/
def overF : Stm := .all [
  put hL 0,
  .unless (eq (at_ hD) 0) <| .loop (.all [
    .ite (eq (.bin .and (.bin .rsh (at_ hI) (at_ hL)) 1) 1) (two50 tNode (at_ hP) (lit qX)) (two50 tNode (lit qX) (at_ hP)), copy 50 (lit qX) (lit lanes),
    put hP (at_ hP + 50), put hL (at_ hL + 1)]) (lt (at_ hL) (at_ hD))]
def over (i path d : E) : Stm := .all [put hI i, put hP path, put hD d, .call fOver]

def lA := q0 + 1200
def lB := q0 + 1208
def lIs := q0 + 1216
/-- How the numbers of 50 bytes at `lA` and `lB` compare, the last byte the highest: 0 where they are one, 1 where the first is less, else 2. -/
def lessF : Stm :=
  let by_ (w : MemWidth) (o : Nat) : Stm := .unless (ne (at_ lIs) 0) <| .unless (eq (.ld w (at_ lA) o) (.ld w (at_ lB) o)) <| .ite (lt (.ld w (at_ lA) o) (.ld w (at_ lB) o)) (put lIs 1) (put lIs 2)
  .all <| [put lIs 0, by_ .b2 48] ++ (List.range 6).map fun i => by_ .b8 (40 - 8 * i)
def less (r : Nat) (a b : E) : Stm := .all [put lA a, put lB b, .call fLess, must r (eq (at_ lIs) 1)]

/-- Map the 32-byte nullifier at `nf` into `(KEY_MIN, KEY_MAX)` (`DRG-GNF/v1`), at `qRt`. -/
def globalNf (nf : E) : Stm := .all [
  clearFrom 0, put lanes (.lit (word "DRG-GNF/")), .st .b2 (lit lanes) 8 (.lit (word "v1")), copy 32 (lit lanes) nf 10,
  .st .b1 (lit lanes) 42 0x1F, .st .b1 (lit lanes) 135 0x80, .call fPermute, copy 50 (lit qRt) (lit lanes), .st .b1 (lit qRt) 49 (1 + .bin .mod (w1 (lit qRt) 49) 254)]

/-! ## The tree of notes -/

def nodeTag : UInt64 := word "DRGPQN1"
def noteTag : UInt64 := word "DRGPN5\x01"
def full (tag : UInt64) (s : Stm) : Stm := .all [clearFrom 17, put lanes (.lit tag), s, .st .b1 (lit lanes) 135 0x9F, .call fPermute]

def nC := q0 + 1224
def nodeF : Stm := full nodeTag (.all ((List.range 4).map fun i => copy 32 (lit lanes) (at_ (nC + 8 * i)) (7 + 32 * i))) ++ copy 32 (lit qDg) (lit lanes)

def empties : List (List UInt64) := [
  [0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000],
  [0x82b733bb430f413f, 0xf76f48de472101b0, 0xc15ae4e32ecc7c94, 0x15749f779b9f4f52],
  [0xc036ac1872ae7dd1, 0x1c80a139b6ef8091, 0x34573a4c09e6c2b5, 0x692098193fecc09b],
  [0x3e4aa5b149842c8b, 0xeff6d32c03cae233, 0x683b21ec1b2edf6c, 0xc6b6ca36a801e4e0],
  [0x7849b8f9229c5f97, 0x23bbd916017b1c37, 0x1b1fee9e669e3ec2, 0x956a121fc0e441bc],
  [0x08e83759e9b2b091, 0xfbf69e869802b7d2, 0x4097e39f3fe7f06f, 0x7d3b3aecc21eb308],
  [0xd7020a869cee63d3, 0x55e3ec62983485c6, 0x628b480ec7e44021, 0x4d4ac286616dfc63],
  [0x9b65bfb002283a4a, 0x53632967d95d5321, 0x167a9a2bcd11ad72, 0x04d41777afaafc88],
  [0xd257d10c08d5938d, 0x00e14a1259d1a789, 0x7760ecb15583c40d, 0xefc1171c4794b25b],
  [0x90cebc7a4bba7d43, 0x4b9e6899b121e235, 0x79002e334caf6d9b, 0xe9173872ee886087],
  [0x2bb094ebeb4ab997, 0x9d8788fe7bdb514f, 0x807b87819189567b, 0x1511aaad35154746],
  [0x97b3cd0818f9817c, 0xefe0a00d8485f955, 0x07fce2b7a258298f, 0x4971abffdee96720]]

/-! ## The op -/

def opF : Stm :=
  let o := at_ qO
  let b := at_ qBody
  let ends (e : E) : Stm := must 932 (eq e (at_ qW))
  let is (i : Nat) (s : Stm) : Stm := when (eq (at_ qKind) (lit i)) s
  .all [
    put qR (mem + at_ qOff), must 930 (le (lit (runLen + viewLen)) memLen), must 930 (le (at_ qOff) (memLen - lit (runLen + viewLen))),
    must 930 (lt (r8 rRoom) (.lit 0x100000000)), must 930 (lt (r8 rOp) (.lit 0x100000000)), must 930 (lt (r8 rWit) (.lit 0x100000000)),
    put qV (rp runLen), put qS (vp viewLen), put qO (at_ qS + r8 rRoom * 50), put qW (o + r8 rOp), put qEnd (at_ qW + r8 rWit), must 930 (le (at_ qEnd) (mem + memLen)),
    must 931 (le (lit (keyLen + 1)) (r8 rOp)), same 931 32 o o kSpend kSealed, allZero 931 18 o (kSpend + 32), allZero 931 18 o (kClear + 32),
    must 931 (eq (kw kShape) (lit startDepth)), must 931 (eq (kw (kShape + 8)) (lit maxDepth)), must 931 (eq (kw (kShape + 16)) (lit near)), must 931 (eq (kw (kShape + 24)) (lit spread)),
    put qKind (w1 o keyLen), put qBody (o + lit (keyLen + 1)), need 932 [le (at_ qKind) 3, eq (at_ qKind) 9], put qNs 0, put qSp 0, put qP 0,
    is 0 <| .all [
      must 932 (le (b + 11) (at_ qW)), put qN (w1 b 8), must 932 (ne (at_ qN) 0), must 932 (le (at_ qN) (lit mostNotes)), put qNotes (b + 11), put qKeys (at_ qNotes + at_ qN * lit noteLen),
      put qExits (at_ qKeys + .bin .lsh (w1 b 9) 5), ends (at_ qExits + w1 b 10 * lit exitLen)],
    is 1 <| .all [put qSp (b + 80), put qNs 1, put qN 3, ends (b + lit (80 + spentLen))],
    -- DRGPAYW/v1. One receipt, one nullifier, and the nonzero outputs in order.
    is 9 <| .all [
      ends (b + 176), put qSp (b + 32), put qNs 1, put qN 1, put qPay (b + 96),
      nonzero 932 32 b 64,
      .ite (eq (w8 b 168) 0)
        (.all [nonzero 932 32 b 96, when (ne (keyDiff (b + 128) (lit gZero)) 0) (put qN 2)])
        (.all [must 932 (eq (w8 b 168) 1), must 932 (le (w8 b 160) (r8 (rOf + 240))),
          allZero 932 32 b 96, nonzero 932 32 b 128, put qPay (b + 128)])],
    is 2 <| .all [put qSp (b + 32), put qNs 1, put qN 3, ends (b + lit (32 + spentLen))],
    is 3 <| .all [
      must 932 (le (b + 67) (at_ qW)), must 932 (le (w1 b) 1), put qNs (w1 b 65), put qP (w1 b 66), must 932 (ne (at_ qNs) 0), must 932 (le (at_ qNs + at_ qP) (lit slots)),
      put qUntil (b + 67), put qSp (at_ qUntil + .bin .lsh (at_ qNs) 3), put qPay (at_ qSp + at_ qNs * lit spentLen), put qBack (at_ qPay + .bin .lsh (at_ qNs) 5), put qPass (at_ qBack + 32),
      put qN (at_ qNs * 3 + 1), ends (at_ qPass + .bin .lsh (at_ qP) 5)]]

/-- The digest that the account's key goes by, at `lanes`. -/
def vkF : Stm := framed "solana-squared.vk.shielded/v5" [(at_ qO, 50), (at_ qO + lit kClear, 50), (at_ qO + lit kPool, 50), (at_ qO + lit kAsset, 72), (at_ qO + lit kVerifier, 65)]
def proofs : E := at_ qT
def countProofs : Stm := put qT (at_ qNs) ++ when (eq (at_ qKind) 3) (put qT (at_ qNs + 1))
def scope : Stm := framedTo (lit qScope) "solana-squared.shielded-scope/v1" [(ofBlock_ 6, 32), (ofBlock_ 1, 32)]
def phaseNotes := 6
def phaseOrdered := 7

def noteF : Stm :=
  let of (a : E) : Stm := copy 32 (lit qDg) a
  let n := at_ qT
  .all [
    .ite (eq (at_ qKind) 0)
      (.all [
        put n_ (at_ qNotes + at_ qI * lit noteLen),
        full noteTag (.all [
          zero 128 (lit lanes) 7, .st .b8 (lit lanes) 7 (w8 n), .st .b8 (lit lanes) (7 + 32) (w8 n 8), copy 32 (lit lanes) n (7 + 40) 16, copy 24 (lit lanes) n (7 + 104) 48]), of (lit lanes)])
      (.ite (eq (at_ qKind) 3)
        (.ite (lt (at_ qI) (at_ qNs)) (of (at_ qPay + .bin .lsh (at_ qI) 5))
          (.ite (eq (at_ qI) (at_ qNs)) (of (at_ qBack))
            (.all [put n_ (at_ qI - at_ qNs - 1), of (at_ qSp + .bin .rsh n 1 * lit spentLen + .bin .lsh (.bin .and n 1) 5 + 128)])))
        (.ite (eq (at_ qKind) 9)
          (of (at_ qPay + .bin .lsh (at_ qI) 5))
          (of (at_ qSp + .bin .lsh (at_ qI) 5 + 96))))]
where n_ := qT

/-! ## A leg begins -/

def begin_ : Stm := .all [
  opened, must 933 (eq (at_ countAt) 2), must 934 (eq ixl 181), idle, put qOff (lit messageLen + hd hStack + hd hHeap),
  intoBy Vault.sysMemset (at_ qOff) 0 (lit runLen),
  toLeg (lit rOf) 96 (dat 1), toLeg (lit (rOf + 96)) 24 (dat 97), toLeg (lit (rOf + 128)) 32 (dat 121), toLeg (lit (rOf + 192)) 32 (hp hInst), setR (rOf + 224) 1, setR (rOf + 232) (w8 ixd 153),
  setR (rOf + 240) (w8 ixd 161), setR rRoom (w4 ixd 169), setR rOp (w4 ixd 173), setR rWit (w4 ixd 177),
  .call fOp, .call fVk, toLeg (lit (rOf + 160)) 32 (lit lanes), countProofs, setR rProofs (.bin .lsh 1 proofs - 1),
  must 935 (eq (.bin .rsh (v8 vNext) (lit (2 * quads))) 0), must 935 (le (v8 vAnchorsN) (lit anchors)),
  must 936 (le (lit startDepth) (v8 vDepth)), must 936 (le (v8 vDepth) (lit maxDepth)),
  must 936 (ne (v8 vNextNf) 0), must 936 (le (v8 vNextNf) (.bin .lsh 1 (v8 vDepth))),
  setHd hPhase (lit phaseNotes)]

/-! ## The proofs -/

def pBuf := q0 + 1300
def pOut := q0 + 2020
def pW (i : Nat) (v : E) : Stm := .st .b2 (lit pBuf) (2 + 10 * i) (lit i) ++ .st .b8 (lit pBuf) (4 + 10 * i) v
def pD (i : Nat) (a : E) (o : Nat := 0) : Stm := .all ((List.range 4).map fun j => pW (i + j) (w8 a (o + 8 * j)))
def pRoot (n : Nat) : Stm := .all [
  .st .b2 (lit pBuf) 0 (lit n), hash (lit pOut) [(lit pBuf, lit (2 + 10 * n))], put qU 1, hash (lit pOut) [(lit qU, 2), (lit pOut, 32)]]

def clearing : Stm :=
  let moved (i o j : Nat) : Stm := .all [
    put qI 0, put qJ 0, .ite (eq (.bin .rsh (r8 o) 63) 0) (put qI (r8 o)) (put qJ (0 - r8 o)), pW i (at_ qI), pW (i + 1) (at_ qJ), pW (i + 2) (kw (kSlack + 8 * j))]
  .all <| [
    pD 0 (lit gZero), pD 4 (lit gZero), pW 4 (kw kAsset), pD 8 (at_ qBody) 33, moved 12 (rOf + 96) 0, moved 15 (rOf + 112) 1, pW 18 (lit near), pD 19 (at_ qBack)] ++
    ((List.range slots).map fun j => .all [
      put qI (lit gZero), put qJ (lit gZero),
      .ite (lt (lit j) (at_ qNs)) (.all [put qI (at_ qSp + lit (j * spentLen + 96)), put qJ (at_ qPay + lit (32 * j))])
        (when (lt (lit j) (at_ qNs + at_ qP)) <| put qI (at_ qPass + .bin .lsh (lit j - at_ qNs) 5)),
      pD (23 + 8 * j) (at_ qI), pD (27 + 8 * j) (at_ qJ)]) ++ [pRoot (23 + 8 * slots)]

def spending : Stm :=
  let s := at_ qL
  let b := at_ qBody
  .all [
    put qD 0,
    when (eq (at_ qKind) 1) <| .all [put qD (w8 b 64 + w8 b 72), framedTo (lit qBind) "solana-squared.shielded-exit/v1" [(lit qScope, 32), (b + 32, 32), (b + 64, 8), (b + 72, 8)]],
    when (eq (at_ qKind) 2) <| framedTo (lit qBind) "solana-squared.shielded-renew/v1" [(lit qScope, 32)],
    when (eq (at_ qKind) 3) <| .all [
      .call fVk, copy 50 (lit qA50) (lit lanes), framedTo (lit qBind) "solana-squared.intent/v1" [(lit qScope, 32), (lit qA50, 50), (at_ qUntil + .bin .lsh (at_ qK) 3, 8)]],
    put qL (at_ qSp + at_ qK * lit spentLen), pD 0 s, pD 4 (lit qScope), .all ((List.range 5).map fun j => pD (8 + 4 * j) s (32 + 32 * j)), pD 28 (lit gZero), pW 32 (at_ qD), pD 33 (lit qBind), pRoot 37]

/-- Pool5PayWordSettlePublic.public_words and the D12/S16 slab key
(`dsig_solana_wire::claim_run::shielded::PAYWORD_KEY_SBF`). -/
def payWordReceipt (receipt : E) : Stm :=
  let s := at_ qSp
  let key : List UInt64 := [0xd3278f50799d5c1a, 0x80eaf5ce9acc18c6, 0xea976910a317afd0, 0x47080b26a7d2b457]
  .all [
    .all (key.zipIdx.map fun (x, i) => must 949 (eq (w8 receipt (aData + 72 + i * 8)) (.lit x))),
    framedTo (lit qBind) "solana-squared.shielded-payword/v1" [(lit qScope, 32)],
    pD 0 s, pD 4 (lit qScope), pD 8 s 32, pD 12 s 64, pD 16 s 96,
    pW 20 (w8 s 128), pW 21 (w8 s 136), pD 22 (lit qBind), pRoot 26]

def spent : Stm :=
  let s := acct 2
  .all [
    opened, must 940 (eq (at_ countAt) 3), must 941 (eq ixl 2), must 942 (eq (hd hPhase) (lit phaseNotes)), must 943 (ne s claims), put qOff (lit messageLen + hd hStack + hd hHeap), .call fOp, countProofs,
    put qK (w1 ixd 1), must 944 (lt (at_ qK) proofs), must 945 (le 168 (w8 s aLen)), same 946 32 s (at_ qO) aOwner kVerifier, must 947 (eq (w8 s aData) (.lit (word "PQSLAB02"))),
    must 948 (eq (w1 s (aData + 137)) 3), must 948 (eq (w1 s (aData + 167)) 0), need 948 [eq (w1 s (aData + 136)) 1, eq (w1 s (aData + 136)) 2], must 948 (le (w1 (at_ qO) kTier) (w1 s (aData + 136))),
    must 948 (eq (w2 s (aData + 158)) 1), scope,
    .ite (eq (at_ qK) (at_ qNs)) (.all [same 949 32 s (at_ qO) (aData + 72) kClear, clearing])
      (.ite (eq (at_ qKind) 9) (payWordReceipt s) (.all [same 949 32 s (at_ qO) (aData + 72) kSealed, spending])),
    same 950 32 s (lit pOut) (aData + 104), setR rShown (.bin .or (r8 rShown) (.bin .lsh 1 (at_ qK)))]

/-! ## The run -/

def pay (n : E) (s : Stm) : Stm := .ite (le n (at_ qPaid)) (put qPaid (at_ qPaid - n) ++ s) (put qMore 0)
def stage (i : Nat) : Stm := .all [setR rStage (lit i), setR rPart 0, setR rSub 0]
def witness : Stm := put gFrom (at_ qW + r8 rUsed) ++ put gEnd (at_ qEnd)
def used : Stm := setR rUsed (at_ gFrom - at_ qW)

/-! ### The commitment -/

/-- The digest of the account in memory, at `lanes`. -/
def commitment : Stm := .all [
  framed "solana-squared.global-nullifiers/v1" [(vp vDepth, 8), (vp vRoot, 50), (vp vNextNf, 8)], copy 50 (lit qA50) (lit lanes),
  put qI 0, put qJ (v8 vNext), .loop (.all [put qI (at_ qI + .bin .and (at_ qJ) 3), put qJ (.bin .rsh (at_ qJ) 2)]) (ne (at_ qJ) 0),
  begin fAbsorb "solana-squared.shielded-notes/v1", part fAbsorb (vp vNext) 4, absorbWord fAbsorb (.bin .lsh (at_ qI) 5),
  put qI 0, put qJ (v8 vNext),
  .loop (.all [absorb fAbsorb (vp vLeft + at_ qI) (.bin .lsh (.bin .and (at_ qJ) 3) 5), put qI (at_ qI + 96), put qJ (.bin .rsh (at_ qJ) 2)]) (ne (at_ qJ) 0), finish fPermute, copy 50 (lit qB50) (lit lanes),
  framed "solana-squared.shielded/v3" [(lit qB50, 50), (vp vAnchors, .bin .lsh (v8 vAnchorsN) 5), (lit qA50, 50)]]

def digestF : Stm :=
  .all [put qHas 0, put yDiv 136, pay (16 + .bin .div (.bin .lsh (v8 vAnchorsN) 5 + 135) (at_ yDiv)) (commitment ++ put qHas 1)]

/-! ### What the account's key takes (`shielded_amm::Op::apply`) -/

def uA := q0 + 2900
def uB := q0 + 2908
def uHi := q0 + 2916
def uLo := q0 + 2924
def uMid := q0 + 2932
def productF : Stm :=
  let hi (e : E) : E := .bin .rsh e 32
  let lo (e : E) : E := .bin .and e (.lit 0xffffffff)
  let a := at_ uA
  let b := at_ uB
  .all [
    put uLo (lo a * lo b), put uMid (hi a * lo b + hi (at_ uLo)), put uHi (hi (at_ uMid) + hi a * hi b), put uMid (lo (at_ uMid) + lo a * hi b),
    put uHi (at_ uHi + hi (at_ uMid)), put uLo (.bin .lsh (at_ uMid) 32 + lo (at_ uLo))]
def product (a b : E) : Stm := .all [put uA a, put uB b, .call fProduct]

def pM := q0 + 2940
def pAbs := q0 + 2956
def pNeg := q0 + 2972
def pHi := q0 + 2988
def pLo := q0 + 2996
def pTo := q0 + 3004
def pOff := q0 + 3012
def thrice (x y n : E) : Stm := .all [product x y, put pTo (at_ uHi), product (at_ uLo) n, put pHi (at_ uHi + at_ pTo * n), put pLo (at_ uLo)]
def atMost (r : Nat) (s : Stm) : Stm := .all [
  put (pHi + 24 + 8) (at_ pHi), put (pHi + 24 + 16) (at_ pLo), s, must r (le (at_ (pHi + 24 + 8)) (at_ pHi)), .unless (ne (at_ (pHi + 24 + 8)) (at_ pHi)) <| must r (le (at_ (pHi + 24 + 16)) (at_ pLo))]
def limit : E := .lit limit_

def traded : Stm :=
  let b := at_ qBody
  let rate (i : Nat) : E := w8 b (33 + 8 * i)
  let m (i : Nat) : E := at_ (pM + 8 * i)
  let abs (i : Nat) : E := at_ (pAbs + 8 * i)
  let neg (i : Nat) : E := at_ (pNeg + 8 * i)
  let asGood (off gave got x y : E) : Stm := thrice got x (lit parts - off) ++ atMost 963 (thrice y gave (lit parts))
  .all [
    must 960 (lt (w8 b 1) limit), must 960 (lt (w8 b 17) limit), must 960 (lt (w8 b 25) limit), must 960 (ne (w8 b 17) 0),
    .ite (eq (w1 b) 1) (.all [put pM (w8 b 17 - w8 b 25), put (pM + 8) (0 - w8 b 1)]) (.all [put pM (0 - w8 b 1 - w8 b 25), put (pM + 8) (w8 b 17)]),
    .all ((List.range 2).map fun i => .all [
      put (pNeg + 8 * i) (.bin .rsh (m i) 63), put (pAbs + 8 * i) (m i), .unless (eq (neg i) 0) <| put (pAbs + 8 * i) (0 - m i),
      must 961 (le (kw kFloor) (abs i)), must 961 (ne (abs i) 0), must 961 (lt (abs i) limit)]),
    must 961 (ne (neg 0) (neg 1)),
    .all ((List.range 4).map fun i => .all [must 962 (ne (rate i) 0), must 962 (lt (rate i) (.lit 0x4000000000000))]),
    put pOff (lit spread), .unless (eq (neg 0) 0) <| put pOff 1, asGood (at_ pOff) (abs 0) (abs 1) (rate 0) (rate 1),
    put pOff 1, .unless (eq (neg 0) 0) <| put pOff (lit spread), asGood (at_ pOff) (abs 1) (abs 0) (rate 3) (rate 2),
    thrice (rate 1) (rate 2) 1, atMost 963 (thrice (rate 0) (rate 3) 1)]

def anchored : Stm := .all [
  put qI 0, put qL (at_ qSp),
  .loop (.all [
    put qJ (vp vAnchors), put qK (at_ qJ + .bin .lsh (v8 vAnchorsN) 5), put qU 0,
    .unless (eq (at_ qJ) (at_ qK)) <| .loop (.all [.unless (ne (keyDiff (at_ qJ) (at_ qL)) 0) <| put qU 1, put qJ (at_ qJ + 32)]) (ne (at_ qJ) (at_ qK)),
    must 964 (eq (at_ qU) 1), put qL (at_ qL + lit spentLen), put qI (at_ qI + 1)]) (lt (at_ qI) (at_ qNs))]

def owe (to n kind data : E) : Stm := .all [
  words4 8 n kind 0, comp (lit qOwed) (lit gBlock) (lit qOwed), comp (lit qOwed) data (lit qOwed), comp (lit qOwed) to (lit qOwed)]
def named (a b : E) : Stm := .all [
  comp (lit qDg) (lit qSalt) (lit qOwed), comp (lit qDg) (lit gZero) (lit qDg), put qJ a, put qK b,
  .unless (eq (at_ qJ) (at_ qK)) <| .loop (.all [comp (lit qDg) (lit qDg) (at_ qJ), put qJ (at_ qJ + 32)]) (ne (at_ qJ) (at_ qK)), same 965 32 (lit qDg) (ofBlock_ 0)]

def dNotes := q0 + 3060
def readF : Stm :=
  let b := at_ qBody
  let is (i : Nat) (s : Stm) : Stm := when (eq (at_ qKind) (lit i)) s
  let mv (i : Nat) : E := r8 (rOf + 96 + 8 * i)
  .all [
    must 966 (ne (kw kFloor) 0), must 966 (lt (kw kFloor) limit), must 966 (ne (kw kAsset) 0), put pM 0, put (pM + 8) 0, zero 32 (lit qOwed),
    is 0 <| .all [
      put qI 0,
      .loop (.all [
        .call fNote, copy 32 (lit dNotes + .bin .lsh (.bin .and (at_ qI) 7) 5) (lit qDg), put qL (at_ qNotes + at_ qI * lit noteLen), put qK (w8 (at_ qL) 8), must 967 (eq (.bin .rsh (at_ qK) 63) 0),
        .ite (eq (w8 (at_ qL)) 0) (put pM (at_ pM + at_ qK) ++ must 967 (eq (.bin .rsh (at_ pM) 63) 0))
          (.all [must 966 (eq (w8 (at_ qL)) (kw kAsset)), put (pM + 8) (at_ (pM + 8) + at_ qK), must 967 (eq (.bin .rsh (at_ (pM + 8)) 63) 0)]),
        put qI (at_ qI + 1)]) (lt (at_ qI) (at_ qN)),
      framedTo (lit qSalt) "solana-squared.shield/v1" [(lit dNotes, .bin .lsh (at_ qN) 5), (b, 8)],
      put qL (at_ qW), .unless (eq (at_ qL) (at_ qExits)) <| .loop (.all [put qL (at_ qL - lit exitLen), owe (at_ qL) (w8 (at_ qL) 32) (w8 (at_ qL) 40) (at_ qL + 48)]) (ne (at_ qL) (at_ qExits)),
      named (at_ qKeys) (at_ qExits)],
    is 1 <| .all [
      put qL (w8 b 64 + w8 b 72), must 967 (le (w8 b 64) (at_ qL)), must 967 (lt (at_ qL) limit), must 967 (ne (at_ qL) 0), put pM (0 - at_ qL), anchored, copy 32 (lit qSalt) b,
      owe (b + 32) (w8 b 64) (0) (lit gZero), named (ofBlock_ 1) (ofBlock_ 2)],
    is 9 <| .all [anchored, copy 32 (lit qSalt) b, named (ofBlock_ 1) (ofBlock_ 2)],
    is 2 <| .all [anchored, copy 32 (lit qSalt) b, named (ofBlock_ 1) (ofBlock_ 2)],
    is 3 <| .all [
      traded, put qL (at_ qUntil), .loop (.all [must 968 (le (r8 (rOf + 240)) (w8 (at_ qL))), put qL (at_ qL + 8)]) (ne (at_ qL) (at_ qSp)), anchored,
      put qL (at_ qPass), .unless (eq (at_ qL) (at_ qW)) <| .loop (.all [nonzero 968 32 (at_ qL), put qL (at_ qL + 32)]) (ne (at_ qL) (at_ qW))],
    .unless (eq (mv 1) (kw kAsset)) <| .all [must 969 (eq (mv 1) 0), must 969 (eq (mv 2) 0)], must 969 (eq (mv 0) (at_ pM)), must 969 (eq (mv 2) (at_ (pM + 8)))]

/-! ### Nullifiers are recorded (`PanZk.Pool.GlobalNullifiers.{stepGrow, stepInsertOne, stepBatch}`) -/

def nNf := q0 + 3480
def nGap := q0 + 3488
def nLo := q0 + 3496
def nHi := q0 + 3504
def nPath := q0 + 3512
def nNext := q0 + 3520
def gap : Stm := .all [has 970 108, put nGap (w8 (at_ gFrom)), put nLo (at_ gFrom + 8), put nHi (at_ gFrom + 58), pass 108, less 971 (at_ nLo) (lit qRt), less 971 (lit qRt) (at_ nHi)]

/-- Double the global tree in place (`depth -> depth + 1`) by hashing `(root, empty_subtree(depth))`. -/
def growStep : Stm :=
  let d := v8 vDepth
  .all [
    must 973 (lt d (lit maxDepth)),
    zero 56 (lit qA50), two50 tLeaf (lit qA50) (lit qA50), copy 50 (lit qB50) (lit lanes),
    put qI 0, .unless (eq d 0) <| .loop (.all [two50 tNode (lit qB50) (lit qB50), copy 50 (lit qB50) (lit lanes), put qI (at_ qI + 1)]) (lt (at_ qI) d),
    two50 tNode (vp vRoot) (lit qB50), zero 56 (lit qX), copy 50 (lit qX) (lit lanes),
    toPlace (lit (runLen + vRoot)) 56 ((List.range 7).map fun i => (.b8, 8 * i, at_ (qX + 8 * i))),
    setV vDepth (d + 1)]

/-- Put the value at `qRt` into the global sorted-gap tree at depth `v8 vDepth`. -/
def insertF : Stm :=
  let d := v8 vDepth
  let plen : E := d * 50
  .all [
    gap, has 970 (plen * 2), put nPath (at_ gFrom), pass (plen * 2), put nNext (v8 vNextNf),
    must 973 (lt (at_ nGap) (at_ nNext)), must 973 (eq (.bin .rsh (at_ nNext) d) 0), zero 56 (lit qX),
    leaf50 (at_ nLo) (at_ nHi), over (at_ nGap) (at_ nPath) d, same 974 50 (lit qX) (vp vRoot),
    leaf50 (at_ nLo) (lit qRt), over (at_ nGap) (at_ nPath) d, copy 50 (lit qB50) (lit qX),
    zero 56 (lit qA50), leaf50 (lit qA50) (lit qA50), over (at_ nNext) (at_ nPath + plen) d, same 974 50 (lit qX) (lit qB50),
    leaf50 (lit qRt) (at_ nHi), over (at_ nNext) (at_ nPath + plen) d,
    toPlace (lit (runLen + vRoot)) 64 ((.b8, 56, at_ nNext + 1) :: (List.range 7).map fun i => (.b8, 8 * i, at_ (qX + 8 * i)))]

/-- Record all nullifiers of the op sequentially, auto-doubling depth when `vNextNf == 2^vDepth`. -/
def spendF : Stm :=
  put qT (.bin .lsh (at_ qNs) 1) ++ when (eq (at_ qKind) 9) (put qT 1) ++
  (.ite (le (at_ qT) (r8 rPart)) (stage 3) <| .all [
    must 973 (le (lit startDepth) (v8 vDepth)), must 973 (le (v8 vDepth) (lit maxDepth)),
    .ite (eq (v8 vNextNf) (.bin .lsh 1 (v8 vDepth)))
      (pay (v8 vDepth + 2) growStep)
      (pay (v8 vDepth * 4 + 6) <| .all [
        put nNf (at_ qSp + .bin .rsh (r8 rPart) 1 * lit spentLen + .bin .lsh (.bin .and (r8 rPart) 1) 5 + 32),
        globalNf (at_ nNf), witness, .call fInsert, used, setR rPart (r8 rPart + 1)])])

/-! ### Notes are added -/

def leftAt : E := .bin .and (at_ qL) 15 * 96
def digit : E := .bin .and (.bin .rsh (v8 vNext) (.bin .lsh (at_ qL) 1)) 3
def aEmpty := q0 + 3600

def addF : Stm :=
  let d := at_ qJ
  .ite (lt (r8 rPart) (at_ qN))
    (pay (lit (quads + 1)) <| .all [
      put qI (r8 rPart), .call fNote, must 978 (eq (.bin .rsh (v8 vNext) (lit (2 * quads))) 0), nonzero 978 32 (lit qDg), put qL 0,
      .loop (.all [
        put qJ digit,
        .ite (lt d 3) (.all [toPlaceCopy (lit (runLen + vLeft) + leftAt + .bin .lsh (.bin .and d 3) 5) 32 (lit qDg), put qL (lit quads)])
          (.all [.all ((List.range 3).map fun i => put (nC + 8 * i) (vp (vLeft + 32 * i) + leftAt)), put (nC + 24) (lit qDg), .call fNode, put qL (at_ qL + 1)])]) (lt (at_ qL) (lit quads)),
      setV vNext (v8 vNext + 1), setR rPart (at_ qI + 1)])
    (pay (lit quads) <| .all [
      .all (empties.zipIdx.flatMap fun (x, l) => x.zipIdx.map fun (w, i) => put (aEmpty + 32 * l + 8 * i) (.lit w)), zero 32 (lit qDg), put qL 0,
      .loop (.all [
        put qJ digit,
        .all ((List.range 4).map fun i => .ite (lt (lit i) d) (put (nC + 8 * i) (vp (vLeft + 32 * i) + leftAt)) (.ite (eq (lit i) d) (put (nC + 8 * i) (lit qDg)) (put (nC + 8 * i) (lit aEmpty + .bin .lsh (at_ qL) 5)))),
        .call fNode, put qL (at_ qL + 1)]) (lt (at_ qL) (lit quads)),
      put qK (v8 vAnchorsN), must 979 (le (at_ qK) (lit anchors)), toPlaceCopy (lit (runLen + vAnchors) + .bin .lsh (at_ qK) 5) 32 (lit qDg),
      .ite (eq (at_ qK) (lit anchors)) (intoBy sysMemmove (at_ qOff + lit (runLen + vAnchors)) (vp (vAnchors + 32)) (lit (32 * anchors))) (setV vAnchorsN (at_ qK + 1)), stage 4])

/-! ### The whole -/

def ends : Stm := .all [
  same 981 32 (lit lanes) (ofBlock_ 2), must 982 (eq (r8 rShown) (r8 rProofs)), setHd hPhase (lit pIdle),
  when (eq (at_ qKind) 3) <| .all [
    copy 32 claims (ofBlock_ 0) (hw hOrder), copy 32 claims (at_ qO + lit kPool) (hw (hOrder + 4)), setHd (hOrder + 8) (kw kAsset), setHd (hOrder + 9) (w1 (at_ qBody)), setHd (hOrder + 10) (w8 (at_ qBody) 1),
    setHd (hOrder + 11) (w8 (at_ qBody) 9), setHd (hOrder + 12) (w8 (at_ qBody) 17), setHd hPhase (lit phaseOrdered)],
  foreign, chain0, .all ((List.range 8).map fun i => link_ (ofBlock_ i)), holds, put qMore 0]

def go : Stm := .all [
  opened, must 983 (eq (at_ countAt) 2), must 984 (eq ixl 5), must 985 (eq (hd hPhase) (lit phaseNotes)), put qOff (lit messageLen + hd hStack + hd hHeap), .call fOp,
  put qPaid 0, .unless (le (w4 ixd 1) (lit prCall)) <| .all [put qPaid (w4 ixd 1 - lit prCall), put yDiv (lit prBlock), divOp .div qPaid qPaid yDiv], put qHas 0, put qMore 1,
  .loop (choose (r8 rStage) [
    (0, .call fDigest ++ when (eq (at_ qHas) 1) (.all [same 980 32 (lit lanes) (ofBlock_ 4), stage 1, put qHas 0])),
    (1, pay 60 (.call fRead ++ stage 2)),
    (2, .call fSpend),
    (3, .call fAdd)]
    (.call fDigest ++ when (eq (at_ qHas) 1) ends)) (eq (at_ qMore) 1)]

/-! ## The pool -/

def fA := q0 + 4000
def fN := q0 + 4008
def fCap := q0 + 4016
def fIs := q0 + 4024
def feeF : Stm :=
  let q (x : E) : E := .bin .div x (at_ yDiv)
  .all [
    put yDiv (lit parts), put fIs (q (at_ fA) * at_ fN + q ((at_ fA - q (at_ fA) * lit parts) * at_ fN + lit (parts - 1))), .unless (le (at_ fIs) (at_ fCap)) <| put fIs (at_ fCap)]
def fee (a n cap : E) : Stm := .all [put fA a, put fN n, put fCap cap, .call fFee]

def sIn := q0 + 4032
def sInOff := q0 + 4040
def sOut := q0 + 4048
def sOutOff := q0 + 4056
def sFee := q0 + 4064
def sNet := q0 + 4072
def sGrown := q0 + 4080
def sRem := q0 + 4088
def sBit := q0 + 4096
def sGot := q0 + 4104
def sWas := q0 + 4112
def sPool := q0 + 4128
def sBefore := q0 + 4160
def sWords := q0 + 4192

def held (r out : Nat) : Stm := .all ((List.range 2).map fun i =>
  .all [must r (le (at_ (sPool + 8 * i)) limit), must r (le (at_ (sPool + 16 + 8 * i)) limit), put (out + 8 * i) (at_ (sPool + 8 * i) + at_ (sPool + 16 + 8 * i)), must r (lt (at_ (out + 8 * i)) limit)])
def poolTag : E := .lit (word "cpm-pool")
def poolDigest (out : Nat) : Stm := words4 poolTag 0 0 0 ++ comp (lit out) (lit sPool) (lit gBlock)

def pool : Stm :=
  let o (i : Nat) : E := hd (hOrder + i)
  let feeWord (i : Nat) : E := w8 ixd (113 + 8 * i)
  let sides (s : Nat → Nat → Stm) : Stm := .ite (eq (o 9) 1) (s 1 0) (s 0 1)
  .all [
    opened, must 990 (eq (at_ countAt) 2), must 991 (eq ixl 177), must 992 (eq (hd hPhase) (lit phaseOrdered)), must 993 (le (feeWord 0) (lit parts)), must 993 (le (feeWord 2) (lit parts)),
    copy 32 (lit sWords) (dat 113), put (sWords + 32) (o 8), framedTo (lit gVk) "solana-squared.vk.fissioned-pool/v1" [(dat 65, 48), (lit sWords, 40)],
    copy 32 (lit sPool) (dat 145), poolDigest sBefore, held 994 sWas,
    must 995 (lt (o 10) limit),
    sides fun i j => .all [
      put sIn (at_ (sPool + 8 * i)), put sInOff (at_ (sPool + 16 + 8 * i)), put sOut (at_ (sPool + 8 * j)), put sOutOff (at_ (sPool + 16 + 8 * j)), fee (o 10) (feeWord (2 * i)) (feeWord (2 * i + 1))],
    put sFee (at_ fIs), put sNet (o 10 - at_ sFee), put sGrown (at_ sIn + at_ sNet), must 995 (ne (at_ sGrown) 0),
    product (at_ sOut) (at_ sNet), put sRem (at_ uHi), put sBit 64,
    .loop (.all [
      put sRem (.bin .lsh (at_ sRem) 1 + .bin .rsh (at_ uLo) 63), put uLo (.bin .lsh (at_ uLo) 1), .unless (lt (at_ sRem) (at_ sGrown)) <| .all [put sRem (at_ sRem - at_ sGrown), put uLo (at_ uLo + 1)],
      put sBit (at_ sBit - 1)]) (ne (at_ sBit) 0),
    sides fun _ j => fee (at_ uLo) (feeWord (2 * j)) (feeWord (2 * j + 1)), put sGot (at_ uLo - at_ fIs),
    must 995 (lt (at_ sGrown + at_ sInOff + at_ sFee) limit), must 995 (le (o 11) (at_ sGot)), must 995 (ne (at_ sGot) 0), must 996 (eq (at_ sGot) (o 12)),
    sides fun i j => .all [
      put (sPool + 8 * i) (at_ sGrown), put (sPool + 16 + 8 * i) (at_ sInOff + at_ sFee), put (sPool + 8 * j) (at_ sOut - at_ uLo), put (sPool + 16 + 8 * j) (at_ sOutOff + at_ fIs)],
    held 994 sRem, poolDigest lCom, same 997 32 (lit lCom) ixd 0 1, must 998 (eq (w8 ixd 33) (at_ sRem - at_ sWas)), must 998 (eq (w8 ixd 41) (at_ (sRem + 8) - at_ (sWas + 8))),
    setHd hPhase (lit pIdle), foreign,
    chain0, link_ (hp hOrder), link_ (hp (hOrder + 4)), link_ (lit lCom), linkW (w8 ixd 33) (o 8) (w8 ixd 41) 0, link_ (lit sBefore), link_ (lit gVk), link_ (hp hInst), linkW 1 (w8 ixd 49) (w8 ixd 57) 0, holds]

def notesParts : List Stm := [blakeF, overF, lessF, branchF, mapRootF, .skip, opF, vkF, digestF, .skip, readF, .skip, .skip, insertF, spendF, noteF, addF, productF, feeF, nodeF]

example : notesParts.length = fNode + 1 - fFirst := rfl

end SolanaLift.Shown.Notes
