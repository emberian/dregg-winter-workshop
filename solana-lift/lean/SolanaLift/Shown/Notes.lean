-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.Show

/-!
# A leg of an account of private notes, and of the pool that its owners trade with

`CLAIMS_NOTES`, `CLAIMS_NOTES_GO`, `CLAIMS_SPENT` and `CLAIMS_POOL` (`dsig_solana_wire::claim_run::shielded`). What the memory of an account of claims has of a leg is, one after another: the run's own words
(`runLen`), the account of notes before it (`viewLen`), the nullifiers of its two active epochs, 50 bytes each, the op with the account's key, and the witness.

`go` carries the leg out on that account: it ends the epochs before the leg's, records the nullifiers, each shown unspent since the account's first epoch, adds the notes, and compares the digest with the
commitment after. A call takes as many steps as its units pay for, and what is between two steps is in the account. The proofs of the spends are checked by the verifier's program in accounts of its own, and
`spent` compares what such an account says with the statement that is computed from the op.

What the state means is `PanZk.Pool.RoutedNullifiersStep`, `Pool5Spend`, `SwapClear`, `SwapPub.Priced` and `PanZk.Zkvm.ProofFission`; that a leg which ends here is a step of those is not proved.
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
def fMapPut := fFirst + 5
def fOp := fFirst + 6
def fVk := fFirst + 7
def fDigest := fFirst + 8
def fAdvance := fFirst + 9
def fRead := fFirst + 10
def fCover := fFirst + 11
def fOpened := fFirst + 12
def fInsert := fFirst + 13
def fSpend := fFirst + 14
def fNote := fFirst + 15
def fAdd := fFirst + 16
def fProduct := fFirst + 17
def fFee := fFirst + 18
def fNode := fFirst + 19

/-! ## The leg in the memory -/

def levels := 8
def depth := 16
def quads := 12
def anchors := 256
def slots := 6
def mostNotes := 8
def near := 4096
def spread := 300
def parts := 10000

/-- The run: its stage, the claim's blocks, the lengths of what follows, how much of the witness is used, which part of a stage is next and what of it, the proofs, a digest under way. -/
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
def rState := 328
def rFed := 528
def rLists := 536
def rList := 544
def runLen := 656

/-- The account: its notes' tree, the roots that notes may be spent under, and the nullifiers' blocks. -/
def vNext := 0
def vLeft := 8
def vAnchorsN := vLeft + 96 * quads
def vAnchors := vAnchorsN + 8
def vStart := vAnchors + 32 * (anchors + 1)
def vCur := vStart + 8
def vClosed := vCur + 8
def vOpen := vClosed + 32
def openLen := 72
def vBefore := vOpen + openLen * (levels + 1)
def vNow := vBefore + 8
def viewLen := vNow + 8

example : viewLen = 10104 := rfl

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
/-- Blocks of the sponge that are paid for, whether there is more to do, and whether the tree of a new block is at `qNew`. -/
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

/-! ## BLAKE3

The map of closed blocks is under BLAKE3, of messages of one or two blocks (`dsig_solana_wire::blake3`). `blakeF` is its compression in the machine's own instructions. -/

def bS := q0 + 752
def bCv := bS + 64
def bAt := bS + 96
def bLen := bS + 104
def bFlags := bS + 112
def bMsg := bS + 120

def blakeIv : List UInt32 := [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
/-- The message word that each round's mixing steps read, in order. -/
def blakeOrder : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8], [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
  [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6], [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4], [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
  [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13]]
/-- What the mixing steps of a round mix. -/
def blakeMixes : List (Nat × Nat × Nat × Nat) := [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15), (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]

/-- The low half of `r` turned to the right by `n`; its upper half is of no matter before and after. -/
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

/-- One block of a message of one chunk: `flags` are 1 for the first, 2 for the last and 8 for the root. -/
def blakeBlock (i len flags : Nat) : Stm := .all [put bAt (lit (bMsg + 64 * i)), put bLen (lit len), put bFlags (lit flags), .call fBlake]
def blakeStart : Stm := .all <| (List.range 4).map fun i => put (bCv + 8 * i) (.lit ((blakeIv.getD (2 * i) 0).toUInt64 ||| (blakeIv.getD (2 * i + 1) 0).toUInt64 <<< 32))
/-- The digest of a tag of eight bytes and 64 more, at `bCv`, where either may be. -/
def blake72 (tag : String) (a b : E) : Stm := .all [
  put bMsg (.lit (word tag)), copy 32 (lit bMsg) a 8, copy 32 (lit bMsg) b 40, zero 56 (lit bMsg) 72, blakeStart, blakeBlock 0 64 1, blakeBlock 1 8 10]
/-- And of a tag and 50 bytes that `s` writes from `bMsg + 8` on, where there are zeros. -/
def blake58 (tag : String) (s : Stm) : Stm := .all [zero 56 (lit bMsg) 8, put bMsg (.lit (word tag)), s, blakeStart, blakeBlock 0 58 11]

/-! ## The map of closed blocks (`tree::Trie`) -/

/-- The place in question, one of its bits, what is beside the path there; a path from the root down and how many there are. -/
def mP := q0 + 1000
def mI := q0 + 1008
def mO := q0 + 1016
def mB := q0 + 1024
def mN := q0 + 1032
def mAll := q0 + 1040
def mQ := q0 + 1048
def mPart := q0 + 1056
def mSame := q0 + 1064
def mFlag := q0 + 1072
def mNew := q0 + 1080
def mOld := q0 + 1112
def mVal := q0 + 1144

/-- Bit `i` of a place, the first of a byte being its highest. -/
def bitOf (p i : E) : E := .bin .and (.bin .rsh (w1 (p + .bin .rsh i 3)) (7 - .bin .and i 7)) 1
/-- What is at `bCv` with `mO` beside it at bit `mI`. -/
def branchF : Stm := .ite (eq (bitOf (at_ mP) (at_ mI)) 1) (blake72 "SSQNODE1" (at_ mO) (lit bCv)) (blake72 "SSQNODE1" (lit bCv) (at_ mO))
/-- The root over what is at `bCv`, at the end of the path to `mP`. -/
def mapRootF : Stm := .all [
  put mI (at_ mAll), .unless (eq (at_ mI) 0) <| .loop (.all [put mI (at_ mI - 1), put mO (at_ mB + .bin .lsh (at_ mI) 5), .call fBranch]) (ne (at_ mI) 0)]
def entry (place value : E) : Stm := blake72 "SSQLEAF1" place value
/-- The path that the witness has next: how many are beside it, and they. -/
def beside : Stm := .all [has 920 1, put mAll (w1 (at_ gFrom)), pass 1, has 920 (.bin .lsh (at_ mAll) 5), put mB (at_ gFrom), pass (.bin .lsh (at_ mAll) 5)]
/-- A block's place, at `qPl`. -/
def place (level run : E) : Stm := blake58 "SSQPLACE" (.all [put (bMsg + 8) (.lit (word "DRG-RNB1")), .st .b4 (lit bMsg) 16 level, .st .b8 (lit bMsg) 20 run]) ++ copy 32 (lit qPl) (lit bCv) ++ put mP (lit qPl)
def value (root : E) : Stm := blake58 "SSQVALUE" (copy 50 (lit bMsg) root 8)

/-- The map's root after the value at `mVal` is put at `mP`, where nothing is yet: at `bCv`. What the path of the witness ends in is nothing, or another entry's leaf. -/
def mapPutF : Stm := .all [
  beside, has 920 1, put mFlag (w1 (at_ gFrom)), pass 1, entry (at_ mP) (lit mVal), copy 32 (lit mNew) (lit bCv), zero 32 (lit mOld),
  .unless (eq (at_ mFlag) 0) <| .all [
    has 920 64, put mQ (at_ gFrom), pass 64, entry (at_ mQ) (at_ mQ + 32), copy 32 (lit mOld) (lit bCv),
    -- They part at some later bit, and above it nothing is beside them.
    put mPart (at_ mAll),
    .loop (.all [
      must 921 (lt (at_ mPart) 256), put mSame 0, .unless (ne (bitOf (at_ mP) (at_ mPart)) (bitOf (at_ mQ) (at_ mPart))) <| .all [put mSame 1, put mPart (at_ mPart + 1)]]) (eq (at_ mSame) 1),
    copy 32 (lit bCv) (lit mNew), put mI (at_ mPart), put mO (lit mOld), .call fBranch, put mO (lit gZero),
    .unless (eq (at_ mPart) (at_ mAll)) <| .loop (.all [put mI (at_ mI - 1), .call fBranch]) (ne (at_ mI) (at_ mAll)),
    copy 32 (lit mNew) (lit bCv)],
  copy 32 (lit bCv) (lit mOld), .call fMapRoot, same 922 32 (lit bCv) (vp vClosed), copy 32 (lit bCv) (lit mNew), .call fMapRoot]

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
/-- The root over what is at `qX`, at leaf `hI`, by its siblings at `hP`, from the lowest. -/
def overF : Stm := .all [
  put hL 0,
  .loop (.all [
    .ite (eq (.bin .and (.bin .rsh (at_ hI) (at_ hL)) 1) 1) (two50 tNode (at_ hP) (lit qX)) (two50 tNode (lit qX) (at_ hP)), copy 50 (lit qX) (lit lanes),
    put hP (at_ hP + 50), put hL (at_ hL + 1)]) (lt (at_ hL) (lit depth))]
def over (i path : E) : Stm := .all [put hI i, put hP path, .call fOver]

def lA := q0 + 1200
def lB := q0 + 1208
def lIs := q0 + 1216
/-- How the numbers of 50 bytes at `lA` and `lB` compare, the last byte the highest: 0 where they are one, 1 where the first is less, else 2. -/
def lessF : Stm :=
  let by_ (w : MemWidth) (o : Nat) : Stm := .unless (ne (at_ lIs) 0) <| .unless (eq (.ld w (at_ lA) o) (.ld w (at_ lB) o)) <| .ite (lt (.ld w (at_ lA) o) (.ld w (at_ lB) o)) (put lIs 1) (put lIs 2)
  .all <| [put lIs 0, by_ .b2 48] ++ (List.range 6).map fun i => by_ .b8 (40 - 8 * i)
def less (r : Nat) (a b : E) : Stm := .all [put lA a, put lB b, .call fLess, must r (eq (at_ lIs) 1)]

/-- The value of the nullifier at `nf` in a block, at `qRt`. -/
def routed (nf level run : E) : Stm := .all [
  clearFrom 0, put lanes (.lit (word "DRG-RNF/")), .st .b2 (lit lanes) 8 (.lit (word "v1")), copy 32 (lit lanes) nf 10, .st .b4 (lit lanes) 42 level, .st .b8 (lit lanes) 46 run,
  .st .b1 (lit lanes) 54 0x1F, .st .b1 (lit lanes) 135 0x80, .call fPermute, copy 50 (lit qRt) (lit lanes), .st .b1 (lit qRt) 49 (1 + .bin .mod (w1 (lit qRt) 49) 254)]

/-! ## The tree of notes -/

def nodeTag : UInt64 := word "DRGPQN1"
def noteTag : UInt64 := word "DRGPN5\x01"
/-- A block of seven bytes of a tag and sixteen words, which it fills with the padding: `s` writes the words from `lanes + 7` on, where the last eight lanes are zero. -/
def full (tag : UInt64) (s : Stm) : Stm := .all [clearFrom 17, put lanes (.lit tag), s, .st .b1 (lit lanes) 135 0x9F, .call fPermute]

def nC := q0 + 1224
/-- The node over the four digests whose places are at `nC`, at `qDg`. -/
def nodeF : Stm := full nodeTag (.all ((List.range 4).map fun i => copy 32 (lit lanes) (at_ (nC + 8 * i)) (7 + 32 * i))) ++ copy 32 (lit qDg) (lit lanes)

/-- The roots of trees without notes, by their height. -/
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

/-- Where the parts of the leg are, and those of its op: what the account's key asks for, and the op in full. -/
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
    must 931 (eq (kw kShape) (lit levels)), must 931 (eq (kw (kShape + 8)) (lit depth)), must 931 (eq (kw (kShape + 16)) (lit near)), must 931 (eq (kw (kShape + 24)) (lit spread)),
    put qKind (w1 o keyLen), put qBody (o + lit (keyLen + 1)), must 932 (le (at_ qKind) 3), put qNs 0, put qSp 0, put qP 0,
    is 0 <| .all [
      must 932 (le (b + 11) (at_ qW)), put qN (w1 b 8), must 932 (ne (at_ qN) 0), must 932 (le (at_ qN) (lit mostNotes)), put qNotes (b + 11), put qKeys (at_ qNotes + at_ qN * lit noteLen),
      put qExits (at_ qKeys + .bin .lsh (w1 b 9) 5), ends (at_ qExits + w1 b 10 * lit exitLen)],
    is 1 <| .all [put qSp (b + 80), put qNs 1, put qN 3, ends (b + lit (80 + spentLen))],
    is 2 <| .all [put qSp (b + 32), put qNs 1, put qN 3, ends (b + lit (32 + spentLen))],
    is 3 <| .all [
      must 932 (le (b + 67) (at_ qW)), must 932 (le (w1 b) 1), put qNs (w1 b 65), put qP (w1 b 66), must 932 (ne (at_ qNs) 0), must 932 (le (at_ qNs + at_ qP) (lit slots)),
      put qUntil (b + 67), put qSp (at_ qUntil + .bin .lsh (at_ qNs) 3), put qPay (at_ qSp + at_ qNs * lit spentLen), put qBack (at_ qPay + .bin .lsh (at_ qNs) 5), put qPass (at_ qBack + 32),
      put qN (at_ qNs * 3 + 1), ends (at_ qPass + .bin .lsh (at_ qP) 5)]]

/-- The digest that the account's key goes by, at `lanes`. -/
def vkF : Stm := framed "solana-squared.vk.shielded/v4" [(at_ qO, 50), (at_ qO + lit kClear, 50), (at_ qO + lit kPool, 50), (at_ qO + lit kAsset, 72), (at_ qO + lit kVerifier, 65)]
/-- How many proofs it takes. -/
def proofs : E := at_ qT
def countProofs : Stm := put qT (at_ qNs) ++ when (eq (at_ qKind) 3) (put qT (at_ qNs + 1))
def scope : Stm := framedTo (lit qScope) "solana-squared.shielded-scope/v1" [(ofBlock_ 6, 32), (ofBlock_ 1, 32)]
def phaseNotes := 6
def phaseOrdered := 7

/-- Note `qI` of the op, in the order of the tree, at `qDg`. -/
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
          -- What the pool's rest is, and then the change of each: the second and third notes of its spend.
          (.ite (eq (at_ qI) (at_ qNs)) (of (at_ qBack))
            (.all [put n_ (at_ qI - at_ qNs - 1), of (at_ qSp + .bin .rsh n 1 * lit spentLen + .bin .lsh (.bin .and n 1) 5 + 128)])))
        (of (at_ qSp + .bin .lsh (at_ qI) 5 + 96)))]
where n_ := qT

/-! ## A leg begins -/

/-- Data: the transaction, the account, its commitment after, lamports, asset and amount moved in, the commitment before, the nonce, the slot; how many active nullifiers there is room for, and the bytes of the
op and of the witness. Accounts: payer (signer), claims. -/
def begin_ : Stm := .all [
  opened, must 933 (eq (at_ countAt) 2), must 934 (eq ixl 181), idle, put qOff (lit messageLen + hd hStack + hd hHeap),
  -- Whatever was written there, nothing of it is taken for work done.
  intoBy Vault.sysMemset (at_ qOff) 0 (lit runLen),
  toLeg (lit rOf) 96 (dat 1), toLeg (lit (rOf + 96)) 24 (dat 97), toLeg (lit (rOf + 128)) 32 (dat 121), toLeg (lit (rOf + 192)) 32 (hp hInst), setR (rOf + 224) 1, setR (rOf + 232) (w8 ixd 153),
  setR (rOf + 240) (w8 ixd 161), setR rRoom (w4 ixd 169), setR rOp (w4 ixd 173), setR rWit (w4 ixd 177),
  .call fOp, .call fVk, toLeg (lit (rOf + 160)) 32 (lit lanes), countProofs, setR rProofs (.bin .lsh 1 proofs - 1),
  must 935 (eq (.bin .rsh (v8 vNext) (lit (2 * quads))) 0), must 935 (le (v8 vAnchorsN) (lit anchors)),
  must 936 (le (v8 vBefore) (r8 rRoom)), must 936 (le (v8 vNow) (r8 rRoom)), must 936 (le (v8 vBefore + v8 vNow + .bin .lsh (at_ qNs) 1) (r8 rRoom)),
  setHd hPhase (lit phaseNotes)]

/-! ## The proofs -/

/-- The words of a circuit whose first words they are, as the verifier's statement has them: how many, and each after its number. -/
def pBuf := q0 + 1300
def pOut := q0 + 2020
def pW (i : Nat) (v : E) : Stm := .st .b2 (lit pBuf) (2 + 10 * i) (lit i) ++ .st .b8 (lit pBuf) (4 + 10 * i) v
def pD (i : Nat) (a : E) (o : Nat := 0) : Stm := .all ((List.range 4).map fun j => pW (i + j) (w8 a (o + 8 * j)))
def pRoot (n : Nat) : Stm := .all [
  .st .b2 (lit pBuf) 0 (lit n), hash (lit pOut) [(lit pBuf, lit (2 + 10 * n))], put qU 1, hash (lit pOut) [(lit qU, 2), (lit pOut, 32)]]

/-- The statement of the clearing. -/
def clearing : Stm :=
  -- What the leg moves of one side: in, and out.
  let moved (i o j : Nat) : Stm := .all [
    put qI 0, put qJ 0, .ite (eq (.bin .rsh (r8 o) 63) 0) (put qI (r8 o)) (put qJ (0 - r8 o)), pW i (at_ qI), pW (i + 1) (at_ qJ), pW (i + 2) (kw (kSlack + 8 * j))]
  .all <| [
    pD 0 (lit gZero), pD 4 (lit gZero), pW 4 (kw kAsset), pD 8 (at_ qBody) 33, moved 12 (rOf + 96) 0, moved 15 (rOf + 112) 1, pW 18 (lit near), pD 19 (at_ qBack)] ++
    ((List.range slots).map fun j => .all [
      put qI (lit gZero), put qJ (lit gZero),
      .ite (lt (lit j) (at_ qNs)) (.all [put qI (at_ qSp + lit (j * spentLen + 96)), put qJ (at_ qPay + lit (32 * j))])
        (when (lt (lit j) (at_ qNs + at_ qP)) <| put qI (at_ qPass + .bin .lsh (lit j - at_ qNs) 5)),
      pD (23 + 8 * j) (at_ qI), pD (27 + 8 * j) (at_ qJ)]) ++ [pRoot (23 + 8 * slots)]

/-- The statement of spend `qK`. -/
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

/-- Take the word of the verifier's program for one of the leg's proofs: that of an account in which it finished a check (`wire::STAGE_*`). Data: which proof. Accounts: payer (signer), claims, the check. -/
def spent : Stm :=
  let s := acct 2
  .all [
    opened, must 940 (eq (at_ countAt) 3), must 941 (eq ixl 2), must 942 (eq (hd hPhase) (lit phaseNotes)), must 943 (ne s claims), put qOff (lit messageLen + hd hStack + hd hHeap), .call fOp, countProofs,
    put qK (w1 ixd 1), must 944 (lt (at_ qK) proofs), must 945 (le 168 (w8 s aLen)), same 946 32 s (at_ qO) aOwner kVerifier, must 947 (eq (w8 s aData) (.lit (word "PQSLAB02"))),
    must 948 (eq (w1 s (aData + 137)) 3), must 948 (eq (w1 s (aData + 167)) 0), need 948 [eq (w1 s (aData + 136)) 1, eq (w1 s (aData + 136)) 2], must 948 (le (w1 (at_ qO) kTier) (w1 s (aData + 136))),
    must 948 (eq (w2 s (aData + 158)) 1), scope,
    .ite (eq (at_ qK) (at_ qNs)) (.all [same 949 32 s (at_ qO) (aData + 72) kClear, clearing]) (.all [same 949 32 s (at_ qO) (aData + 72) kSealed, spending]),
    same 950 32 s (lit pOut) (aData + 104), setR rShown (.bin .or (r8 rShown) (.bin .lsh 1 (at_ qK)))]

/-! ## The run -/

/-- `s` where so many blocks are paid for, else the call is over. -/
def pay (n : E) (s : Stm) : Stm := .ite (le n (at_ qPaid)) (put qPaid (at_ qPaid - n) ++ s) (put qMore 0)
def stage (i : Nat) : Stm := .all [setR rStage (lit i), setR rPart 0, setR rSub 0]
/-- The witness from where it is used up to; and how much of it is used now. -/
def witness : Stm := put gFrom (at_ qW + r8 rUsed) ++ put gEnd (at_ qEnd)
def used : Stm := setR rUsed (at_ gFrom - at_ qW)

/-! ### The commitment -/

def dHead := q0 + 2100
def dOpen := q0 + 2200
def dText := "solana-squared.routed-active/v1"

/-- The digest of the account in the memory, at `lanes`, given those of its two active lists. -/
def commitment : Stm := .all [
  .all ((List.range (levels + 1)).map fun i => copy 66 (lit (dOpen + 66 * i)) (vp (vOpen + openLen * i)) ++ .st .b8 (lit (dOpen + 66 * i)) 58 (v8 (vOpen + openLen * i + 64))),
  put dHead (lit levels), put (dHead + 8) (lit depth), put (dHead + 16) (v8 vStart), put (dHead + 24) (v8 vCur),
  framed "solana-squared.routed-nullifiers/v2" [(lit dHead, 32), (rp rList, 50), (rp (rList + 56), 50), (lit dOpen, lit (66 * (levels + 1))), (vp vClosed, 32)], copy 50 (lit qA50) (lit lanes),
  -- The path of the next note, those of its nodes that are full.
  put qI 0, put qJ (v8 vNext), .loop (.all [put qI (at_ qI + .bin .and (at_ qJ) 3), put qJ (.bin .rsh (at_ qJ) 2)]) (ne (at_ qJ) 0),
  begin fAbsorb "solana-squared.shielded-notes/v1", part fAbsorb (vp vNext) 4, absorbWord fAbsorb (.bin .lsh (at_ qI) 5),
  put qI 0, put qJ (v8 vNext),
  .loop (.all [absorb fAbsorb (vp vLeft + at_ qI) (.bin .lsh (.bin .and (at_ qJ) 3) 5), put qI (at_ qI + 96), put qJ (.bin .rsh (at_ qJ) 2)]) (ne (at_ qJ) 0), finish fPermute, copy 50 (lit qB50) (lit lanes),
  framed "solana-squared.shielded/v3" [(lit qB50, 50), (vp vAnchors, .bin .lsh (v8 vAnchorsN) 5), (lit qA50, 50)]]

/-- A block of a list's digest, or the commitment: then `qHas` is 1, and it is at `lanes`. -/
def digestF : Stm :=
  let len := at_ qK
  .all [
    put qHas 0,
    .ite (lt (r8 rLists) 2)
      (pay 1 <| .all [
        .ite (eq (r8 rLists) 0) (put qL (at_ qS) ++ put qK (v8 vBefore * 50)) (put qL (at_ qS + v8 vBefore * 50) ++ put qK (v8 vNow * 50)),
        put dHead 31, putText (dHead + 8) dText, .st .b8 (lit dHead) 39 8, put yDiv 50, .st .b8 (lit dHead) 47 (.bin .div len (at_ yDiv)), .st .b8 (lit dHead) 55 len,
        put yFrom (r8 rFed), put yTo (at_ yFrom + 136), .unless (le (at_ yTo) (len + 63)) <| put yTo (len + 63),
        copy 200 (lit lanes) (rp rState), put sPos 0, ofBlock 0 (lit dHead) 63, ofBlock 63 (at_ qL) len,
        .ite (eq (at_ yTo - at_ yFrom) 136) (.all [toLeg (lit rState) 200 (lit lanes), setR rFed (at_ yTo)])
          (.all [
            finish fPermute, zero 56 (lit qX), copy 50 (lit qX) (lit lanes), toPlaceCopy (lit rList + .bin .and (r8 rLists) 1 * 56) 56 (lit qX), setR rLists (r8 rLists + 1),
            intoBy Vault.sysMemset (at_ qOff + lit rState) 0 200, setR rFed 0])])
      (put yDiv 136 ++ pay (32 + .bin .div (.bin .lsh (v8 vAnchorsN) 5 + 135) (at_ yDiv)) (.all [setR rLists 0, commitment, put qHas 1]))]

/-! ### Epochs end (`RoutedVerifier::advance_to`) -/

/-- The root of a block's tree without nullifiers: the gap from the least value to the greatest, and empty leaves. -/
def newBlock : Stm := .all [
  zero 56 (lit qA50), .st .b8 (lit qB50) 48 (.lit 0xffff), .all ((List.range 6).map fun i => .st .b8 (lit qB50) (8 * i) (.lit 0xffffffffffffffff)),
  zero 56 (lit qNew), two50 tLeaf (lit qA50) (lit qB50), copy 50 (lit qNew) (lit lanes), two50 tLeaf (lit qA50) (lit qA50), copy 50 (lit qB50) (lit lanes),
  put qI 0, .loop (.all [two50 tNode (lit qNew) (lit qB50), copy 50 (lit qNew) (lit lanes), two50 tNode (lit qB50) (lit qB50), copy 50 (lit qB50) (lit lanes), put qI (at_ qI + 1)]) (lt (at_ qI) (lit depth))]

/-- Where level `qL`'s open block is in the leg. -/
def openAt : E := lit (runLen + vOpen) + .bin .and (at_ qL) 15 * lit openLen
def openPtr : E := vp vOpen + .bin .and (at_ qL) 15 * lit openLen
def setsAt (n : E) : E := at_ qOff + lit (runLen + viewLen) + n * 50

def advanceF : Stm :=
  let cur := v8 vCur
  .all [
    put yDiv (kw kEpoch), .unless (ne (at_ yDiv) 0) <| put yDiv 1, put qI (.bin .div (r8 (rOf + 240)) (at_ yDiv)),
    .ite (le (at_ qI) cur) (stage 2) <| .ite (eq (at_ qHas) 0) (pay (lit (2 * depth + 2)) (newBlock ++ put qHas 1)) <| .all [
      -- The block of this level ends with the epoch.
      put qL (r8 rSub), put qJ 0, .unless (lt (lit levels) (at_ qL)) <| .unless (ne (.bin .and (cur + 1) (.bin .lsh 1 (at_ qL) - 1)) 0) <| put qJ 1,
      .ite (eq (at_ qJ) 1)
        (pay 46 <| .all [
          value (openPtr + 8), copy 32 (lit mVal) (lit bCv), place (at_ qL) (.bin .rsh cur (at_ qL)), witness, .call fMapPut, used, toLeg (lit (runLen + vClosed)) 32 (lit bCv),
          toPlace openAt openLen ([(.b8, 0, .bin .rsh (cur + 1) (at_ qL)), (.b8, 64, 1)] ++ (List.range 7).map fun i => (.b8, 8 + 8 * i, at_ (qNew + 8 * i))), setR rSub (at_ qL + 1)])
        (.all [
          put qK (v8 vNow), intoBy sysMemmove (setsAt 0) (at_ qS + v8 vBefore * 50) (at_ qK * 50), setV vBefore (at_ qK), setV vNow 0, setV vCur (cur + 1), setR rSub 0])]]

/-! ### What the account's key takes (`shielded_amm::Op::apply`) -/

def uA := q0 + 2900
def uB := q0 + 2908
def uHi := q0 + 2916
def uLo := q0 + 2924
def uMid := q0 + 2932
/-- `uA * uB`, all 128 bits. -/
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
/-- `x * y * n` at `pHi` and `pLo`, for a small `n`. -/
def thrice (x y n : E) : Stm := .all [product x y, put pTo (at_ uHi), product (at_ uLo) n, put pHi (at_ uHi + at_ pTo * n), put pLo (at_ uLo)]
/-- The product at `pHi` and `pLo` is at most the one that `s` leaves there. -/
def atMost (r : Nat) (s : Stm) : Stm := .all [
  put (pHi + 24 + 8) (at_ pHi), put (pHi + 24 + 16) (at_ pLo), s, must r (le (at_ (pHi + 24 + 8)) (at_ pHi)), .unless (ne (at_ (pHi + 24 + 8)) (at_ pHi)) <| must r (le (at_ (pHi + 24 + 16)) (at_ pLo))]
/-- Lamports and amounts are fewer than this. -/
def limit : E := .lit limit_

/-- What a trade moves into the account, for a pool that is another account, and that it may pay its owners the op's rate (Lean `SwapPub.Priced`). -/
def traded : Stm :=
  let b := at_ qBody
  let rate (i : Nat) : E := w8 b (33 + 8 * i)
  let m (i : Nat) : E := at_ (pM + 8 * i)
  let abs (i : Nat) : E := at_ (pAbs + 8 * i)
  let neg (i : Nat) : E := at_ (pNeg + 8 * i)
  -- `got * x * (parts - off) <= y * gave * parts`.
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

/-- Each spend is under a root of the account. -/
def anchored : Stm := .all [
  put qI 0, put qL (at_ qSp),
  .loop (.all [
    put qJ (vp vAnchors), put qK (at_ qJ + .bin .lsh (v8 vAnchorsN) 5), put qU 0,
    .unless (eq (at_ qJ) (at_ qK)) <| .loop (.all [.unless (ne (keyDiff (at_ qJ) (at_ qL)) 0) <| put qU 1, put qJ (at_ qJ + 32)]) (ne (at_ qJ) (at_ qK)),
    must 964 (eq (at_ qU) 1), put qL (at_ qL + lit spentLen), put qI (at_ qI + 1)]) (lt (at_ qI) (at_ qNs))]

/-- `qOwed := ` what is owed when so many lamports of a kind, with these data, are for `to`, and then `qOwed`. -/
def owe (to n kind data : E) : Stm := .all [
  words4 8 n kind 0, comp (lit qOwed) (lit gBlock) (lit qOwed), comp (lit qOwed) data (lit qOwed), comp (lit qOwed) to (lit qOwed)]
/-- The digest of a transaction, its salt at `qSalt`, what it pays above at `qOwed`, and its accounts from `a` to `b`, is the leg's. -/
def named (a b : E) : Stm := .all [
  comp (lit qDg) (lit qSalt) (lit qOwed), comp (lit qDg) (lit gZero) (lit qDg), put qJ a, put qK b,
  .unless (eq (at_ qJ) (at_ qK)) <| .loop (.all [comp (lit qDg) (lit qDg) (at_ qJ), put qJ (at_ qJ + 32)]) (ne (at_ qJ) (at_ qK)), same 965 32 (lit qDg) (ofBlock_ 0)]

def dNotes := q0 + 3060
/-- Whether the op is one that the account's key takes, in this transaction, and moves what the leg does. -/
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
      -- The exits from the last to the first.
      put qL (at_ qW), .unless (eq (at_ qL) (at_ qExits)) <| .loop (.all [put qL (at_ qL - lit exitLen), owe (at_ qL) (w8 (at_ qL) 32) (w8 (at_ qL) 40) (at_ qL + 48)]) (ne (at_ qL) (at_ qExits)),
      named (at_ qKeys) (at_ qExits)],
    is 1 <| .all [
      put qL (w8 b 64 + w8 b 72), must 967 (le (w8 b 64) (at_ qL)), must 967 (lt (at_ qL) limit), must 967 (ne (at_ qL) 0), put pM (0 - at_ qL), anchored, copy 32 (lit qSalt) b,
      owe (b + 32) (w8 b 64) (0) (lit gZero), named (ofBlock_ 1) (ofBlock_ 2)],
    is 2 <| .all [anchored, copy 32 (lit qSalt) b, named (ofBlock_ 1) (ofBlock_ 2)],
    is 3 <| .all [
      traded, put qL (at_ qUntil), .loop (.all [must 968 (le (r8 (rOf + 240)) (w8 (at_ qL))), put qL (at_ qL + 8)]) (ne (at_ qL) (at_ qSp)), anchored,
      put qL (at_ qPass), .unless (eq (at_ qL) (at_ qW)) <| .loop (.all [nonzero 968 32 (at_ qL), put qL (at_ qL + 32)]) (ne (at_ qL) (at_ qW))],
    .unless (eq (mv 1) (kw kAsset)) <| .all [must 969 (eq (mv 1) 0), must 969 (eq (mv 2) 0)], must 969 (eq (mv 0) (at_ pM)), must 969 (eq (mv 2) (at_ (pM + 8)))]

/-! ### Nullifiers are recorded (`RoutedVerifier::{accept, commit}`) -/

def cBorn := q0 + 3400
def cH := q0 + 3408
def cLeft := q0 + 3416
def cN := q0 + 3424
def cL := q0 + 3432
def cQ := q0 + 3440
def cR := q0 + 3448
def cOn := q0 + 3456
def cHit := q0 + 3464
def cAt := q0 + 3472
/-- The block of level `cL` and number `cAt` there, if the block that is so many after the first is the one that is looked for. -/
def hit (q : E) : Stm := .ite (eq (at_ cLeft) 0) (.all [put cHit 1, put cAt q, put cOn 0]) (put cLeft (at_ cLeft - 1))
/-- The block that is number `cLeft` of the cover of the epochs from `cBorn` to before `cH` (`routed_nullifiers::cover`): `cHit` is 1, and its level and number are `cL` and `cAt`. Or there is none, and
`cLeft` is by how many it is past the last. -/
def coverF : Stm :=
  let start : E := .bin .lsh (at_ cQ) (at_ cL)
  .all [
    put cHit 0, put cN (lit levels), put cL 0, put cQ (at_ cBorn), put cOn 1, put cR 0,
    .loop (.ite (eq (at_ cN) 0)
      (.all [
        -- The top level has as many as there are.
        put cR (.bin .rsh (at_ cH - start) (at_ cL)),
        .ite (lt (at_ cLeft) (at_ cR)) (.all [put cHit 1, put cAt (at_ cQ + at_ cLeft)]) (.all [put cLeft (at_ cLeft - at_ cR), put cQ (at_ cQ + at_ cR), put cR (at_ cH - start)]), put cOn 0])
      (.ite (lt (at_ cH) (start + .bin .lsh 1 (at_ cL))) (.all [put cR (at_ cH - start), put cOn 0])
        (.all [
          when (eq (.bin .and (at_ cQ) 1) 1) (hit (at_ cQ) ++ put cQ (at_ cQ + 1)), put cQ (.bin .rsh (at_ cQ) 1),
          .unless (eq (at_ cHit) 1) <| .all [put cL (at_ cL + 1), put cN (at_ cN - 1)]]))) (eq (at_ cOn) 1),
    -- And down again.
    .unless (eq (at_ cHit) 1) <| .unless (eq (at_ cL) 0) <| put cOn 1 ++ .loop (.all [
      put cL (at_ cL - 1), put cQ (.bin .lsh (at_ cQ) 1),
      .unless (lt (at_ cR) (.bin .lsh 1 (at_ cL))) <| .all [hit (at_ cQ), put cQ (at_ cQ + 1), put cR (at_ cR - .bin .lsh 1 (at_ cL))],
      .unless (ne (at_ cL) 0) <| put cOn 0]) (eq (at_ cOn) 1)]

/-- The nullifier in question, and a gap of a tree: its place and its ends. -/
def nNf := q0 + 3480
def nGap := q0 + 3488
def nLo := q0 + 3496
def nHi := q0 + 3504
def nPath := q0 + 3512
def nNext := q0 + 3520
def pathLen := 50 * depth
def gap : Stm := .all [has 970 108, put nGap (w8 (at_ gFrom)), put nLo (at_ gFrom + 8), put nHi (at_ gFrom + 58), pass 108, less 971 (at_ nLo) (lit qRt), less 971 (lit qRt) (at_ nHi)]

/-- The closed block of level `cL` and number `cAt` has not the value at `qRt`: its root is in the map, and the value is inside a gap of its tree. The witness has the root, the path in the map, the gap and its
path. -/
def openedF : Stm := .all [
  has 970 50, put nNext (at_ gFrom), pass 50, value (at_ nNext), copy 32 (lit mVal) (lit bCv), place (at_ cL) (at_ cAt), entry (lit qPl) (lit mVal), beside, .call fMapRoot, same 972 32 (lit bCv) (vp vClosed),
  gap, has 970 (lit pathLen), put nPath (at_ gFrom), pass (lit pathLen), must 971 (eq (.bin .rsh (at_ nGap) (lit depth)) 0),
  leaf50 (at_ nLo) (at_ nHi), over (at_ nGap) (at_ nPath), same 972 50 (lit qX) (at_ nNext)]

/-- Put the value at `qRt` into the open block of level `qL`: the gap that it is in is cut there, and the part after it is the next leaf. The witness has the gap, its path, and that of the next leaf once the
gap is cut. -/
def insertF : Stm :=
  let o := openPtr
  .all [
    gap, has 970 (lit (2 * pathLen)), put nPath (at_ gFrom), pass (lit (2 * pathLen)), put nNext (w8 o 64), must 973 (lt (at_ nGap) (at_ nNext)), must 973 (eq (.bin .rsh (at_ nNext) (lit depth)) 0), zero 56 (lit qX),
    leaf50 (at_ nLo) (at_ nHi), over (at_ nGap) (at_ nPath), same 974 56 (lit qX) o 0 8,
    leaf50 (at_ nLo) (lit qRt), over (at_ nGap) (at_ nPath), copy 50 (lit qB50) (lit qX),
    zero 56 (lit qA50), leaf50 (lit qA50) (lit qA50), over (at_ nNext) (at_ nPath + lit pathLen), same 974 50 (lit qX) (lit qB50),
    leaf50 (lit qRt) (at_ nHi), over (at_ nNext) (at_ nPath + lit pathLen),
    toPlace openAt openLen ((.b8, 64, at_ nNext + 1) :: (List.range 7).map fun i => (.b8, 8 + 8 * i, at_ (qX + 8 * i)))]

/-- The next part of the nullifiers' witness. `rSub` counts those of one nullifier: first is where its horizon is, which `rState` has from then on, then its openings, then its insertions. -/
def spendF : Stm :=
  let cur := v8 vCur
  .ite (le (.bin .lsh (at_ qNs) 1) (r8 rPart)) (stage 4) <| .all [
    put nNf (at_ qSp + .bin .rsh (r8 rPart) 1 * lit spentLen + .bin .lsh (.bin .and (r8 rPart) 1) 5 + 32),
    .ite (eq (r8 rSub) 0)
      (pay 4 <| .all [
        witness, has 970 8, put cH (w8 (at_ gFrom)), pass 8, must 975 (le (v8 vStart) (at_ cH)), must 975 (le (at_ cH) cur), must 975 (le (cur - at_ cH) 1),
        -- It is none of those of the epochs from there on.
        put qJ (at_ cH),
        .loop (.all [
          routed (at_ nNf) 0 (at_ qJ), .ite (eq (at_ qJ) cur) (put qI (at_ qS + v8 vBefore * 50) ++ put qK (at_ qI + v8 vNow * 50)) (put qI (at_ qS) ++ put qK (at_ qI + v8 vBefore * 50)),
          .unless (eq (at_ qI) (at_ qK)) <| .loop (differ 976 50 (at_ qI) (lit qRt) ++ put qI (at_ qI + 50)) (ne (at_ qI) (at_ qK)), put qJ (at_ qJ + 1)]) (le (at_ qJ) cur),
        setR rState (at_ cH), used, setR rSub 1])
      (.all [
        put cBorn (v8 vStart), put cH (r8 rState), put cLeft (r8 rSub - 1), .call fCover,
        .ite (eq (at_ cHit) 1)
          (pay (lit (depth + 60)) <| .all [routed (at_ nNf) (at_ cL) (at_ cAt), witness, .call fOpened, used, setR rSub (r8 rSub + 1)])
          (.ite (le (at_ cLeft) (lit levels))
            (pay (lit (4 * depth + 6)) <| .all [
              put qL (at_ cLeft), routed (at_ nNf) (at_ qL) (.bin .rsh cur (at_ qL)), witness, .call fInsert, used, setR rSub (r8 rSub + 1),
              .unless (ne (at_ qL) 0) <| .all [
                -- Among the epoch's, in order.
                must 977 (lt (v8 vBefore + v8 vNow) (r8 rRoom)), put qI 0, put qJ (at_ qS + v8 vBefore * 50), put qU 1,
                .unless (eq (v8 vNow) 0) <| .loop (.all [
                  put lA (at_ qJ), put lB (lit qRt), .call fLess, put qU 0, .unless (ne (at_ lIs) 1) <| .all [put qI (at_ qI + 1), put qJ (at_ qJ + 50), .unless (.mk .ge (at_ qI) (v8 vNow)) <| put qU 1]]) (eq (at_ qU) 1),
                put qK (v8 vBefore + at_ qI), intoBy sysMemmove (setsAt (at_ qK) + 50) (at_ qJ) ((v8 vNow - at_ qI) * 50), toPlaceCopy (lit (runLen + viewLen) + at_ qK * 50) 50 (lit qRt), setV vNow (v8 vNow + 1)]])
            (.all [setR rState 0, setR rPart (r8 rPart + 1), setR rSub 0]))])]

/-! ### Notes are added -/

/-- Level `qL` of the path of the next note: its full nodes, and how many they are. -/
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
      -- The root after them is kept, and the oldest is not when there are too many.
      put qK (v8 vAnchorsN), must 979 (le (at_ qK) (lit anchors)), toPlaceCopy (lit (runLen + vAnchors) + .bin .lsh (at_ qK) 5) 32 (lit qDg),
      .ite (eq (at_ qK) (lit anchors)) (intoBy sysMemmove (at_ qOff + lit (runLen + vAnchors)) (vp (vAnchors + 32)) (lit (32 * anchors))) (setV vAnchorsN (at_ qK + 1)), stage 5])

/-! ### The whole -/

/-- The leg is what its claim says: an account of these notes has the commitment after, and every proof was shown. An order for a pool waits for the pool's leg. -/
def ends : Stm := .all [
  same 981 32 (lit lanes) (ofBlock_ 2), must 982 (eq (r8 rShown) (r8 rProofs)), setHd hPhase (lit pIdle),
  when (eq (at_ qKind) 3) <| .all [
    copy 32 claims (ofBlock_ 0) (hw hOrder), copy 32 claims (at_ qO + lit kPool) (hw (hOrder + 4)), setHd (hOrder + 8) (kw kAsset), setHd (hOrder + 9) (w1 (at_ qBody)), setHd (hOrder + 10) (w8 (at_ qBody) 1),
    setHd (hOrder + 11) (w8 (at_ qBody) 9), setHd (hOrder + 12) (w8 (at_ qBody) 17), setHd hPhase (lit phaseOrdered)],
  foreign, chain0, .all ((List.range 8).map fun i => link_ (ofBlock_ i)), holds, put qMore 0]

/-- Carry a leg on. Data: the compute units to spend. Accounts: payer (signer), claims. -/
def go : Stm := .all [
  opened, must 983 (eq (at_ countAt) 2), must 984 (eq ixl 5), must 985 (eq (hd hPhase) (lit phaseNotes)), put qOff (lit messageLen + hd hStack + hd hHeap), .call fOp,
  put qPaid 0, .unless (le (w4 ixd 1) (lit prCall)) <| .all [put qPaid (w4 ixd 1 - lit prCall), put yDiv (lit prBlock), divOp .div qPaid qPaid yDiv], put qHas 0, put qMore 1,
  .loop (choose (r8 rStage) [
    (0, .call fDigest ++ when (eq (at_ qHas) 1) (.all [same 980 32 (lit lanes) (ofBlock_ 4), stage 1, put qHas 0])), (1, .call fAdvance), (2, pay 60 (.call fRead ++ stage 3)), (3, .call fSpend), (4, .call fAdd)]
    (.call fDigest ++ when (eq (at_ qHas) 1) ends)) (eq (at_ qMore) 1)]

/-! ## The pool -/

def fA := q0 + 4000
def fN := q0 + 4008
def fCap := q0 + 4016
def fIs := q0 + 4024
/-- The fee of `fN` parts of ten thousand of an amount `fA`, rounded up, no more than `fCap`. -/
def feeF : Stm :=
  let q (x : E) : E := .bin .div x (at_ yDiv)
  .all [
    put yDiv (lit parts), put fIs (q (at_ fA) * at_ fN + q ((at_ fA - q (at_ fA) * lit parts) * at_ fN + lit (parts - 1))), .unless (le (at_ fIs) (at_ fCap)) <| put fIs (at_ fCap)]
def fee (a n cap : E) : Stm := .all [put fA a, put fN n, put fCap cap, .call fFee]

/-- What the pool has of the two sides, that which grows and the other, each with what is not of its product; their fees; and the pool before, for its digest. -/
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

/-- What it has of lamports and of tokens. -/
def held (r out : Nat) : Stm := .all ((List.range 2).map fun i =>
  -- Lamports and their fees are words 0 and 2, tokens and what was kept of them words 1 and 3.
  .all [must r (le (at_ (sPool + 8 * i)) limit), must r (le (at_ (sPool + 16 + 8 * i)) limit), put (out + 8 * i) (at_ (sPool + 8 * i) + at_ (sPool + 16 + 8 * i)), must r (lt (at_ (out + 8 * i)) limit)])
def poolTag : E := .lit (word "cpm-pool")
def poolDigest (out : Nat) : Stm := words4 poolTag 0 0 0 ++ comp (lit out) (lit sPool) (lit gBlock)

/-- The leg of the pool that the last leg gave its order: the order is run here, as the pool's program does (Lean `PanZk.Zkvm.ProofFission`). Data: the account's commitment after, lamports and tokens moved in,
the nonce, the slot; the digest of the book in its key, the pool's fees, and the pool before. Accounts: payer (signer), claims. -/
def pool : Stm :=
  let o (i : Nat) : E := hd (hOrder + i)
  let feeWord (i : Nat) : E := w8 ixd (113 + 8 * i)
  -- Which side the order pays in: tokens where it sells them.
  let sides (s : Nat → Nat → Stm) : Stm := .ite (eq (o 9) 1) (s 1 0) (s 0 1)
  .all [
    opened, must 990 (eq (at_ countAt) 2), must 991 (eq ixl 177), must 992 (eq (hd hPhase) (lit phaseOrdered)), must 993 (le (feeWord 0) (lit parts)), must 993 (le (feeWord 2) (lit parts)),
    copy 32 (lit sWords) (dat 113), put (sWords + 32) (o 8), framedTo (lit gVk) "solana-squared.vk.fissioned-pool/v1" [(dat 65, 48), (lit sWords, 40)],
    copy 32 (lit sPool) (dat 145), poolDigest sBefore, held 994 sWas,
    must 995 (lt (o 10) limit),
    sides fun i j => .all [
      put sIn (at_ (sPool + 8 * i)), put sInOff (at_ (sPool + 16 + 8 * i)), put sOut (at_ (sPool + 8 * j)), put sOutOff (at_ (sPool + 16 + 8 * j)), fee (o 10) (feeWord (2 * i)) (feeWord (2 * i + 1))],
    put sFee (at_ fIs), put sNet (o 10 - at_ sFee), put sGrown (at_ sIn + at_ sNet), must 995 (ne (at_ sGrown) 0),
    -- `sOut * sNet / sGrown`: bit by bit, and what is left stays below the divisor.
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

def notesParts : List Stm := [blakeF, overF, lessF, branchF, mapRootF, mapPutF, opF, vkF, digestF, advanceF, readF, coverF, openedF, insertF, spendF, noteF, addF, productF, feeF, nodeF]

example : notesParts.length = fNode + 1 - fFirst := rfl

end SolanaLift.Shown.Notes
