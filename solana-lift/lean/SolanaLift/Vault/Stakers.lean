-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.TokenProgram

/-!
# Stakers: their bonds, their certificates, and what a conviction takes

`dsig_solana_wire::samasika`, `dsig_solana_wire::finality`; the rules are `PanZk.Zkvm.Samasika.Slashing` and `Certify`. A staker has an account of its own: its stake, whom it stands behind, what stands behind
it, and both as they were when each of the last four epochs began. The vault has the total, now and then, and the root of the tree of stakes, whose nodes are in pages of 32 leaves.

* `bond`, `unbond`, `release`: a staker's own stake. What moves a stake asks first that nothing is owed for whom it stood behind (`clearF`).
* `slash`, `share`: what two statements, or a promise that was broken, or a strip that is not the header's, take from who signed them, and from what stood behind it.
* `certify`: the next statement of the chain, by more than two thirds of what is left of its table.

Every field is written where it is, so a staker that stands behind itself is no case of its own: its account is then both.
-/

namespace SolanaLift.Vault.Stakers
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Life SealedQueue
open SolanaLift.Vault.Crossing (sf apart)

set_option autoImplicit false

def opBond := 37
def opUnbond := 38
def opRelease := 39
def opSlash := 40
def opCertify := 41
def opAnchor := 41
def opShare := 69

def ratifyTag : UInt64 := word "SSQRTFY1"
def anchorPayloadTag : String := "SSQANCH1"
def anchorSealLen : Nat := 112
def maxL1AnchorSeats : Nat := 27

/-! ## Layouts -/

/-- The vault: the stake in the table, how many places were ever given, one more than the last that was given up. -/
def vStaked := vUnbond + 8
def vPlaces := vStaked + 8
def vVacant := vPlaces + 4
/-- How many epochs began of which it has the table, and the last four: root and total. -/
def vEpochs := vDensity + 4
def vSnaps := vEpochs + 8
/-- The epoch whose table certifies the next statement; when a table of later days was taken up, for the last four such; the weight of the convicted in the last four tables. -/
def vTableEpoch := vFinal + 80
def vRenewed := vTableEpoch + 8
def vConvicted := vRenewed + 64
example : vVacant + 5 = vWindSlots ∧ vSnaps + 160 = vFinal ∧ vConvicted + 32 = vGap := by decide

/-- A staker's account. -/
def sKey := 8
def sVrf := 40
def sPayout := 72
def sBonded := 104
def sUnbonding := 112
def sRelease := 120
def sPlace := 128
def sConvicted := 132
def sSince := 133
def sTo := 141
def sToSince := 173
def sBehind := 181
def sBegun := 189
def sWeights := 197
def sConvictedIn := 229
def sLiable := 237
def sStoodBegun := 238
/-- Behind whom, that one's `since`, and how much, for each of four epochs. -/
def sStood := 246
def stoodLen := 48
def stakerLen := sStood + 4 * stoodLen

/-- A page: the nodes below its top, leaves first, and for each leaf one more than the place given up before it. -/
def pNodes := 8
def pVacant := 8 + 32 * 62
def pageLen := pVacant + 4 * 32

def stakerTag : UInt64 := word "SSQSTAKE"
def pageTag : UInt64 := word "SSQTABLE"

/-! ## Words -/

def kBase := own + 1200
def kVault := kBase
def kRecord := kBase + 8
def kHolder := kBase + 16
/-- Where the key is of whom a stake stands behind; what changes there, from and to; whether it is to be written down that it does; whether it is counted. -/
def kTo := kBase + 24
def kWas := kBase + 32
def kIs := kBase + 40
def kJoins := kBase + 48
def kCounted := kBase + 56
/-- How many epochs of the ledger have begun, and the slots of this chain that one has. -/
def kNext := kBase + 64
def kEpochLen := kBase + 72
/-- An account whose weight is written down. -/
def kAcc := kBase + 80
def kWeight := kBase + 88
def kPayer := kBase + 96
def kPage := kBase + 104
def kMake := kBase + 112
def kLayer := kBase + 120
def kN := kBase + 128
def kPlace := kBase + 136
/-- A division. -/
def kNum := kBase + 144
def kUnit := kBase + 152
def kQuot := kBase + 160
def kRem := kBase + 168
def kBit := kBase + 176
/-- The climb through the pages. -/
def kNode := kBase + 184
def kStake := kBase + 216
def kI := kBase + 248
def kPos := kBase + 256
def kFirst := kBase + 264
def kSpan := kBase + 272
def kEmpty := kBase + 280
def kSib := kBase + 288
/-- What a stake owes, for whom, and where it stood. -/
def kGuilty := kBase + 296
def kOwed := kBase + 304
def kAt := kBase + 312
def kOf := kBase + 320
def kJ := kBase + 328
def kFound := kBase + 336
def kUntil := kBase + 344
def kAmount := kBase + 352
def kNew := kBase + 360
/-- What was signed: pointer and length of each of two. -/
def kSaid := kBase + 368
def kCount := kBase + 400
def kSigned := kBase + 408
def kPrev := kBase + 416
def kLess := kBase + 424
def kLeft := kBase + 432
def kTable := kBase + 440
def kGuiltyOf := kBase + 448
def kEpoch := kBase + 456
def kSlot := kBase + 464
def kBonds := kBase + 472
def kMint := kBase + 480
def kBounty := kBase + 488
def kName := kBase + 496
def kTaken := kBase + 504
/-- A node of a tree of published data, 48 bytes, and the digest that comes with it. -/
def kLeaf := kBase + 528
def kPath := kBase + 576
/-- The tops of empty trees, by height. -/
def kTops := kBase + 640
example : kTops + 640 ≤ heap + 32768 ∧ wWord + 160 ≤ kBase ∧ tokenAt + 32 ≤ kBase := by decide

def rec_ := at_ kRecord
def vlt := at_ kVault

/-! ## Functions -/

def fQuot := 71
def fEpochs := 72
def fStaker := 73
def fWeigh := 74
def fStand := 75
def fOwed := 76
def fClear := 77
def fPage := 78
def fLayer := 79
def fEnter := 80
def fSpend := 81

/-- `n / m` at `kQuot` for the words at `kNum` and `kUnit`, and what is left at `kRem`. One bit after another: `m` is below 2^63 and not zero. -/
def quotF : Stm := .all [
  put kQuot 0, put kRem 0, put kBit 64,
  .loop (.all [
    put kBit (at_ kBit - 1), put kRem (.bin .or (.bin .lsh (at_ kRem) 1) (.bin .and (.bin .rsh (at_ kNum) (at_ kBit)) 1)), put kQuot (.bin .lsh (at_ kQuot) 1),
    .unless (lt (at_ kRem) (at_ kUnit)) <| put kRem (at_ kRem - at_ kUnit) ++ put kQuot (at_ kQuot + 1)]) (ne (at_ kBit) 0)]
def quot (n m : E) : Stm := put kNum n ++ put kUnit m ++ .call fQuot

/-- The most a slot of this chain may be, so that no product below wraps. -/
def maxSlot : UInt64 := 0x40000000000000

/-- How many epochs of the vault's ledger have begun: none before its first slot. -/
def epochsF : Stm := .all [
  clock, must 700 (lt slotNow (.lit maxSlot)), must 701 (ne (field vlt vSlotLen) 0), must 701 (le (field vlt vSlotLen) (lit maxSlotLen)),
  put kEpochLen (field vlt vSlotLen * lit epochSlots), put kNext 0,
  .unless (lt slotNow (field vlt vGenesis)) <| quot (slotNow - field vlt vGenesis) (at_ kEpochLen) ++ put kNext (at_ kQuot + 1)]

/-- The last slot in which a stake that leaves the table now stays at risk, at `kUntil`: the window, from when no epoch is drawn with it any more and no certificate is taken by it (`Rules.releasedAfter`). -/
def releasedAfter : Stm := .all [
  put kUntil slotNow, .unless (eq (at_ kNext) 0) <| put kUntil (field vlt vGenesis + (at_ kNext + 2) * at_ kEpochLen),
  addTo kUntil (field vlt vUnbond)]

/-- The address of the staker whose key is at `k`, at `pdaAt`. -/
def stakerAt (k : E) : Stm := .all [putName 0 "SSQSTAKE", findPda [(lit (nameAt 0), 8), (vlt + lit aKey, 32), (k, 32)]]

/-- What every staker's account is. -/
def shaped (r : Nat) (a : E) : Stm := .all [
  must r (eq (w8 a aLen) (lit stakerLen)), must r (eq (w8 a (sf 0)) (.lit stakerTag)), must r (le (w1 a (sf sConvicted)) 1)]

/-- The account at `kAcc` is that of a staker of the vault. -/
def stakerF : Stm := .all [owned 702 (at_ kAcc), shaped 703 (at_ kAcc), stakerAt (at_ kAcc + lit (sf sKey)), isPda 704 (at_ kAcc)]
def isStaker (a : E) : Stm := put kAcc a ++ .call fStaker

/-- Whether 32 bytes are others, as a word that is not zero. -/
def other32 (a b : E) (oa ob : Nat) : E :=
  let d (i : Nat) : E := .bin .xor (w8 a (oa + 8 * i)) (w8 b (ob + 8 * i))
  .bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))

/-- Forty and forty-eight times `i`, as shifts: how far they reach can be read off them. -/
def times40 (i : E) : E := .bin .lsh i 5 + .bin .lsh i 3
def times48 (i : E) : E := .bin .lsh i 5 + .bin .lsh i 4
example : vSnaps + 40 = vSnaps + 32 + 8 ∧ stoodLen = 48 := by decide

/-- `s` for each of the last four epochs that began and of which the word at `begun` says that nothing is written down. -/
def eachBegun (begun : E) (s : E → Stm) : Stm := .all <| (List.range 4).map fun i =>
  let e := at_ kNext - lit (i + 1)
  .unless (lt (at_ kNext) (lit (i + 1))) <| .unless (lt e begun) <| s (.bin .and e 3)

/-- What the signature of the staker at `kAcc` counts for, at `kWeight`, written down for the epochs that began since the account changed: before it changes again. Not where the word at `kCounted` is 0. Each word
is written in any case, as it was where there is nothing new: so what is written does not hang on what is found. -/
def weighF : Stm :=
  let a := at_ kAcc
  let new (s : Stm) : Stm := .unless (eq (at_ kCounted) 0) s
  .all [
    put kWeight (w8 a (sf sBehind)), .unless (eq (w1 a (sf sConvicted)) 0) <| put kWeight 0, .unless (ne (w8 a (sf sBonded)) 0) <| put kWeight 0,
    .all <| (List.range 4).map fun i =>
      let e := at_ kNext - lit (i + 1)
      let at_e := a + .bin .lsh (.bin .and e 3) 3
      .all [put kN (w8 at_e (sf sWeights)), new <| .unless (lt (at_ kNext) (lit (i + 1))) <| .unless (lt e (w8 a (sf sBegun))) <| put kN (at_ kWeight), .st .b8 at_e (sf sWeights) (at_ kN)],
    put kN (w8 a (sf sBegun)), new <| .unless (le (at_ kNext) (at_ kN)) <| put kN (at_ kNext), .st .b8 a (sf sBegun) (at_ kN)]
def weigh (a : E) : Stm := .all [put kCounted 1, put kAcc a, .call fWeigh]

/-- Where the stake at `kRecord` stands, written down for the epochs that began since its owner changed it. -/
def standing : Stm := .all [
  eachBegun (w8 rec_ (sf sStoodBegun)) fun i => .all [
    put kAt (rec_ + times48 i), copy 40 (at_ kAt) rec_ (sf sStood) (sf sTo), .st .b8 (at_ kAt) (sf (sStood + 40)) (w8 rec_ (sf sBonded))],
  .unless (le (at_ kNext) (w8 rec_ (sf sStoodBegun))) <| .st .b8 rec_ (sf sStoodBegun) (at_ kNext)]

/-- What the stake at `kRecord` has behind the staker whose key is at `kTo`, and whose account is at `kHolder`, goes from `kWas` to `kIs`. Whether it is counted there is at `kCounted`: not where that staker has
left, came back since, or was convicted. Where `kJoins` is 1 it is to be counted from now on. -/
def standF : Stm :=
  let h := at_ kHolder
  .all [
    stakerAt (at_ kTo), isPda 705 h, put kCounted 0,
    .unless (ne (other32 h pid aOwner 0) 0) <| .all [
      -- It is given to be written: its words are, also where nothing is counted.
      owned 706 h, shaped 706 h, must 747 (ne (w1 h aWritable) 0),
      .unless (ne (at_ kJoins) 1) <| copy 32 rec_ (at_ kTo) (sf sTo) ++ .st .b8 rec_ (sf sToSince) (w8 h (sf sSince)),
      put kCounted 1, .unless (eq (w1 h (sf sConvicted)) 0) <| put kCounted 0, .unless (eq (w8 h (sf sSince)) (w8 rec_ (sf sToSince))) <| put kCounted 0,
      .unless (eq (other32 h rec_ (sf sKey) (sf sTo)) 0) <| put kCounted 0,
      put kAcc h, .call fWeigh, put kN (w8 h (sf sBehind)),
      .unless (ne (at_ kCounted) 1) <| .all [
        must 707 (le (at_ kWas) (at_ kN)), put kN (at_ kN - at_ kWas), must 707 (le (at_ kIs) (.lit 0xffffffffffffffff - at_ kN)), put kN (at_ kN + at_ kIs)],
      .st .b8 h (sf sBehind) (at_ kN)]]
/-- Whom it stands behind already. -/
def stand (holder was is : E) : Stm := .all [put kHolder holder, put kTo (rec_ + lit (sf sTo)), put kJoins 0, put kWas was, put kIs is, .call fStand]

/-- What the stake at `kRecord` owes for the staker at `kGuilty`, at `kOwed`: the most that stood behind it in one of the tables it is liable for (`Staker::owes`). -/
def owedF : Stm :=
  let g := at_ kGuilty
  let cin := w8 g (sf sConvictedIn)
  .all [
    put kOwed 0,
    .unless (eq (w1 g (sf sConvicted)) 0) <| .unless (eq (other32 g rec_ (sf sKey) (sf sKey)) 0) <| .all <| (List.range 4).map fun i =>
      let e := cin - lit i
      .unless (lt cin (lit i)) <| .unless (eq (.bin .and (.bin .rsh (w1 g (sf sLiable)) (lit i)) 1) 0) <| .all [
        put kAt 0,
        .unless (lt e (w8 rec_ (sf sStoodBegun))) <| put kAt (rec_ + lit (sf sTo)) ++ put kN (w8 rec_ (sf sBonded)),
        .unless (.mk .ge e (w8 rec_ (sf sStoodBegun))) <| .unless (lt 4 (w8 rec_ (sf sStoodBegun) - e)) <|
          put kAt (rec_ + lit (sf sStood) + times48 (.bin .and e 3)) ++ put kN (w8 (at_ kAt) 40),
        .unless (eq (at_ kAt) 0) <| .unless (le (at_ kN) (at_ kOwed)) <| .unless (ne (other32 (at_ kAt) g 0 (sf sKey)) 0) <|
          .unless (ne (w8 (at_ kAt) 32) (w8 g (sf sSince))) <| put kOwed (at_ kN)],
    put kN (w8 rec_ (sf sBonded)), addTo kN (w8 rec_ (sf sUnbonding)), .unless (le (at_ kOwed) (at_ kN)) <| put kOwed (at_ kN)]

/-- The stake at `kRecord` owes nothing for whom it stood behind: the account of each of those is among the instruction's, if only as the address of one that is closed. -/
def clearF : Stm := .all <| (List.range 5).map fun j =>
  let (o, n) := if j = 0 then (sTo, sBonded) else (sStood + stoodLen * (j - 1), sStood + stoodLen * (j - 1) + 40)
  .unless (eq (w8 rec_ (sf n)) 0) <| .unless (eq (other32 rec_ rec_ (sf o) (sf sKey)) 0) <| .all [
    stakerAt (rec_ + lit (sf o)), put kFound 0, put kJ 0,
    .loop (.all [
      put kAt (w8 (lit table + .bin .lsh (at_ kJ) 3)), .unless (ne (other32 (at_ kAt) (lit pdaAt) aKey 0) 0) <| put kFound (at_ kAt), put kJ (at_ kJ + 1)]) (lt (at_ kJ) (at_ countAt)),
    must 708 (ne (at_ kFound) 0),
    .unless (ne (other32 (at_ kFound) pid aOwner 0) 0) <| .all [shaped 709 (at_ kFound), put kGuilty (at_ kFound), .call fOwed, must 710 (eq (at_ kOwed) 0)]]

/-! ## The table -/

/-- The account at `kPage` is the page number `kN` of the layer `kLayer`. With `kMake`, who is at `kPayer` pays for one that is not there. A page is made with those above it, so above one that is there no other is to
be made. Whichever it is, it is whole and given to be written (`page_whole`). -/
def pageF : Stm :=
  let p := at_ kPage
  let seeds : List (E × E) := [(lit (nameAt 0), 8), (vlt + lit aKey, 32), (lit kLayer, 1), (lit kN, 4)]
  .all [
    putName 0 "SSQTABLE",
    Crossing.ifOwned p (.all [owned 711 p, findPda seeds, isPda 711 p, put kMake 0])
      (.all [must 713 (eq (at_ kMake) 1), create (at_ kPayer) p seeds (lit pageLen), must 713 (eq (w8 p aLen) (lit pageLen)), .st .b8 p (sf 0) (.lit pageTag)]),
    must 712 (eq (w8 p aLen) (lit pageLen)), must 712 (eq (w8 p (sf 0)) (.lit pageTag)), must 748 (ne (w1 p aWritable) 0)]
def page (l : Nat) (p : E) : Stm := .all [put kPage p, put kLayer (lit l), put kN (.bin .rsh (at_ kPlace) (lit (5 * (l + 1)))), .call fPage]
/-- The four above the place at `kPlace`, which are the accounts from `i` on. -/
def pages (i : Nat) (make : E) : Stm := put kMake make ++ .all ((List.range 4).map fun l => page l (acct (i + l)))

/-- `samasika::EMPTY`, below the top. -/
def tops : List UInt64 := [
  0, 0, 0, 0,
  0x71fe978c1728895c, 0xf89665e82686ef93, 0x4afeaa7ad18d7413, 0xc887180442b348b1,
  0xbd1e253663a34c13, 0xb1987052638fda42, 0xa9b765bafbbc40b4, 0x6aca6686c94730ea,
  0x76d5becdefe11e9d, 0x6e156ad629817807, 0xf39568c73506e9dd, 0x4bf39e2550c928fe,
  0xcd37393b14adb9c9, 0x67fbf8c3b14f4407, 0x6d80034697e48c60, 0x4396c6c5b8b0f8ae,
  0x93b54c9d91959553, 0xdf4a038ca347ce14, 0x701916fa893bd891, 0x74397ab0c8aaec75,
  0xdd6861f33071e8ba, 0x1afa9005deab3701, 0xee64c0abb9adc630, 0x88ca435c02ca6bc0,
  0x7993ee8a7d9dd882, 0xb2b14990bd752186, 0x3142748b21bc1129, 0xb0b6645eaefa7199,
  0xed3e27cad752789e, 0xdd77bcda1f22e3e0, 0x3aeea7703b5eef26, 0xdcd1b166ee371bab,
  0xb0cc9fb19491a9cb, 0x5f9fd5187356a815, 0x964ea6b9d9209266, 0xf8526e47addbc02a,
  0x54f5bf6f4d08b3e1, 0xf96d8ccd985add4f, 0xd10a39cf4234f052, 0xe8e2e6de65691932,
  0x7d6baf3dfddd0faa, 0x48ee6e840d1cdc56, 0x976d16b79893c594, 0x397746789d46ab78,
  0x43ce1599442fedbc, 0xb0456e4c12f3d8e5, 0x7cae7e1de1fd323d, 0x9662b9d2b02c74d5,
  0x11ec9f9e6aca62a7, 0x687f8bf60948f045, 0x77a21c5392515a02, 0x9b3aa0c7326b48ec,
  0xce193db2ad870248, 0x2254b751cdad5bca, 0x33bdee022d9d5aea, 0x4829be4858be0ab5,
  0xbf98b4332b8b7783, 0x0eca66e9e7ba90b5, 0xef620fa77c3a8b34, 0xef9d793bd9523459,
  0x9b686e2f2a53c7d2, 0xb9f86812763c11d5, 0x76f5be35a056f4d0, 0x4533aec1b8850e31,
  0x904d067166329ca4, 0x23bea94aeef7631d, 0xa383225f87c3e014, 0x9c5e50e9ec470c05,
  0x848b790817ef40a2, 0x03ae7bb6fadf1478, 0xa135b258e16fac04, 0x762380d3c7603c55,
  0x51ee1523fbd672b5, 0x37f690b2f96de613, 0x672660a9e9f11490, 0x7235578cc987dc31]
example : tops.length = 4 * 20 := by decide

/-- Five levels in the page at `kPage`: the node at `kNode` goes to the place `kI` of its leaves, and what is above it is at `kNode` afterwards. A node that is zero is the top of an empty tree. -/
def layerF : Stm :=
  let nodes := at_ kPage + lit (sf pNodes)
  .all [
    put kFirst 0, put kSpan 32,
    .loop (.all [
      put kPos (at_ kFirst + at_ kI), must 714 (lt (at_ kPos) 62), copy 32 (nodes + .bin .lsh (at_ kPos) 5) (lit kNode),
      put kSib (nodes + .bin .lsh (at_ kFirst + .bin .xor (at_ kI) 1) 5),
      .unless (ne (.bin .or (.bin .or (w8 (at_ kSib)) (w8 (at_ kSib) 8)) (.bin .or (w8 (at_ kSib) 16) (w8 (at_ kSib) 24))) 0) <| put kSib (at_ kEmpty),
      .unless (ne (.bin .and (at_ kI) 1) 0) <| compress fPermute (lit kStake) (lit kNode) (at_ kSib),
      .unless (eq (.bin .and (at_ kI) 1) 0) <| compress fPermute (lit kStake) (at_ kSib) (lit kNode),
      copy 32 (lit kNode) (lit kStake),
      put kEmpty (at_ kEmpty + 32), put kFirst (at_ kFirst + at_ kSpan), put kSpan (.bin .rsh (at_ kSpan) 1), put kI (.bin .rsh (at_ kI) 1)]) (ne (at_ kSpan) 1)]

/-- The leaf of the staker at `kRecord`, whose stake was `kWas` and is `kIs`, goes into the four pages, whose first is the account number `kJ`, and the vault has the new table. The epochs that began so far have it
as it was. -/
def enterF : Stm := .all [
  zero 32 (lit kNode),
  .unless (eq (at_ kIs) 0) <| .all [zero 32 (lit kStake), put kStake (at_ kIs), compress fPermute (lit kNode) (rec_ + lit (sf sVrf)) (lit kStake)],
  .all <| tops.zipIdx.map fun (w, i) => put (kTops + 8 * i) (.lit w), put kEmpty (lit kTops),
  .all <| (List.range 4).map fun l => .all [
    put kPage (w8 (lit table + .bin .lsh (at_ kJ + lit l) 3)), put kI (.bin .and (.bin .rsh (at_ kPlace) (lit (5 * l))) 31), .call fLayer],
  eachBegun (field vlt vEpochs) fun i => .all [
    put kAt (vlt + times40 i), copy 32 (at_ kAt) vlt (sf vSnaps) (sf vTable), .st .b8 (at_ kAt) (sf (vSnaps + 32)) (field vlt vStaked), .st .b8 (vlt + .bin .lsh i 3) (sf vConvicted) 0],
  .unless (le (at_ kNext) (field vlt vEpochs)) <| .st .b8 vlt (sf vEpochs) (at_ kNext),
  must 715 (le (at_ kWas) (field vlt vStaked)), must 715 (le (at_ kIs) (.lit 0xffffffffffffffff - (field vlt vStaked - at_ kWas))),
  .st .b8 vlt (sf vStaked) (field vlt vStaked - at_ kWas + at_ kIs), copy 32 vlt (lit kNode) (sf vTable)]
def enter (i : Nat) (was is : E) : Stm := .all [put kWas was, put kIs is, put kJ (lit i), .call fEnter]

/-- The word of the page `p` of leaves for the place at `kPlace`. -/
def vacantAt (p : E) : E := p + .bin .lsh (.bin .and (at_ kPlace) 31) 2
def giveUp (p : E) : Stm := .st .b4 (vacantAt p) (sf pVacant) (w4 vlt (sf vVacant)) ++ .st .b4 vlt (sf vVacant) (at_ kPlace + 1)

/-! ## What all of them ask -/

def isBonds (r : Nat) (a : E) : Stm := same r 32 a vlt aKey (sf vBond)

/-- Nine tenths of the tokens at `kAmount` are burnt, and the rest are the bounty: from the vault's account. -/
def spendF : Stm := .unless (eq (at_ kAmount) 0) <| .all [
  quot (at_ kAmount) 10,
  token tBurn (at_ kBonds) (at_ kMint) vlt (at_ kAmount - at_ kQuot) true, token tTransfer (at_ kBonds) (at_ kBounty) vlt (at_ kQuot) true]
/-- The accounts for that: the vault's, its mint, and another. -/
def spends (i : Nat) : Stm := .all [
  notOurs 714 (acct i), notOurs 714 (acct (i + 1)), notOurs 714 (acct (i + 2)),
  isBonds 716 (acct i), same 717 32 (acct (i + 1)) vlt aKey (sf vMint), otherKey 718 (acct (i + 2)) (acct i), put kBonds (acct i), put kMint (acct (i + 1)), put kBounty (acct (i + 2))]

/-- Every two of the accounts `ks`, but for those that are both among `one`: stakers' accounts, of which one may be another. An instruction asks for this right after how many accounts there are. -/
def pairs (ks one : List Nat) : List (Nat × Nat) := ks.flatMap fun i => ks.filterMap fun j => if i < j && !(one.contains i && one.contains j) then some (i, j) else none

/-! ## A staker's own stake -/

def iAmount := 1
def iVrf := 9
def iTo := 41
def bondLen := 73

/-- The place the next staker gets: the last one that was given up, or a new one. -/
def nextPlace : Stm := .all [
  put kPlace (w4 vlt (sf vVacant) - 1),
  .unless (ne (w4 vlt (sf vVacant)) 0) <| must 730 (lt (w4 vlt (sf vPlaces)) (lit (2 ^ 20))) ++ put kPlace (w4 vlt (sf vPlaces))]
def takePlace (p : E) : Stm := .all [
  put kN (w4 vlt (sf vVacant)),
  .unless (ne (at_ kN) 0) <| .st .b4 vlt (sf vPlaces) (at_ kPlace + 1),
  .unless (eq (at_ kN) 0) <| .st .b4 vlt (sf vVacant) (w4 (vacantAt p) (sf pVacant))]

def bondKs : List Nat := [0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13]
def bondApart := pairs bondKs [2, 3, 4]
/-- A stake, or more of one; and where it goes back to, the key it is drawn with and the staker it stands behind, anew each time. Data: the amount, the key, that staker. Accounts: staker (signer), vault, its
record, the record of the staker it stood behind (of a new one: its own), that of the staker it names, its tokens, where they go back to, the vault's tokens, token program, System program, the four pages above
its place; then those of the others it stood behind. -/
def bond : Stm := .all [
  must 720 (le 14 (at_ countAt)), apart 725 bondApart, must 721 (eq ixl (lit bondLen)), signer 722 (acct 0), isSystem 723 (acct 9),
  put kPayer (acct 0), put kVault (acct 1), put kRecord (acct 2), isLive vlt, isBonds 724 (acct 7),
  notOurs 719 (acct 5), notOurs 719 (acct 7),
  .call fEpochs, put kNew 1, .unless (ne (other32 rec_ pid aOwner 0) 0) <| put kNew 0,
  .unless (ne (at_ kNew) 1) <| .all [
    -- The vault's entries alone need no producer.
    must 726 (ne (w1 vlt (sf vEntries)) 1), must 726 (eq (acct 3) (acct 2)), nextPlace, putName 0 "SSQSTAKE",
    create (acct 0) rec_ [(lit (nameAt 0), 8), (vlt + lit aKey, 32), (acct 0 + lit aKey, 32)] (lit stakerLen), must 726 (eq (w8 rec_ aLen) (lit stakerLen)),
    .st .b8 rec_ (sf 0) (.lit stakerTag), copy 32 rec_ (acct 0) (sf sKey) aKey, .st .b4 rec_ (sf sPlace) (at_ kPlace), .st .b8 rec_ (sf sSince) slotNow,
    copy 32 rec_ (acct 0) (sf sTo) aKey, .st .b8 rec_ (sf sToSince) slotNow, .st .b8 rec_ (sf sBegun) (at_ kNext), .st .b8 rec_ (sf sStoodBegun) (at_ kNext)],
  .unless (ne (at_ kNew) 0) <| .all [isStaker rec_, .call fClear, put kPlace (w4 rec_ (sf sPlace))],
  must 727 (eq (w1 rec_ (sf sConvicted)) 0), same 728 32 rec_ (acct 0) (sf sKey) aKey,
  -- Where it goes back to: tokens of the mint, not the vault's.
  isKey 729 (acct 6) aOwner tokenKey, must 731 (eq (w8 (acct 6) aLen) 165), same 732 32 (acct 6) vlt aData (sf vMint), must 733 (eq (w1 (acct 6) (aData + 108)) 1), otherKey 734 (acct 6) (acct 7),
  put kAmount (w8 ixd iAmount), put kLeft (w8 rec_ (sf sBonded)), weigh rec_, standing,
  .unless (ne (at_ kNew) 0) <| stand (acct 3) (at_ kLeft) 0,
  copy 32 rec_ ixd (sf sVrf) iVrf, copy 32 rec_ (acct 6) (sf sPayout) aKey,
  must 735 (le (at_ kAmount) (.lit 0xffffffffffffffff - w8 rec_ (sf sBonded))), .st .b8 rec_ (sf sBonded) (w8 rec_ (sf sBonded) + at_ kAmount),
  -- A stake is the least or more. One that has none left, or all of it on the way out, may name only.
  .unless (.mk .ge (w8 rec_ (sf sBonded)) (field vlt vMinBond)) <| must 736 (eq (.bin .or (at_ kNew) (.bin .or (at_ kAmount) (w8 rec_ (sf sBonded)))) 0),
  put kHolder (acct 4), put kTo (ixd + lit iTo), put kJoins 1, put kWas 0, put kIs (w8 rec_ (sf sBonded)), .call fStand, must 737 (eq (at_ kCounted) 1),
  .unless (eq (at_ kAmount) 0) <| token tTransfer (acct 5) (acct 7) (acct 0) (at_ kAmount) false,
  pages 10 1,
  .unless (ne (at_ kNew) 1) <| takePlace (acct 10),
  enter 10 (at_ kLeft) (w8 rec_ (sf sBonded))]

def unbondKs : List Nat := [1, 2, 3, 4, 5, 6, 7]
def unbondApart := pairs unbondKs [2, 3]
/-- Some or all of a stake leaves the table, and stays at risk until no epoch is drawn with it any more and then for the vault's window. Data: the amount. Accounts: staker (signer), vault, its record, that of the
staker it stands behind, its four pages, and the accounts of the others it stood behind. -/
def unbond : Stm := .all [
  must 740 (le 8 (at_ countAt)), apart 742 unbondApart, must 741 (eq ixl 9), put kVault (acct 1), put kRecord (acct 2), isVault vlt,
  isStaker rec_, .call fClear, signer 743 (acct 0), same 743 32 rec_ (acct 0) (sf sKey) aKey,
  .call fEpochs, put kAmount (w8 ixd iAmount), put kPlace (w4 rec_ (sf sPlace)), weigh rec_, standing,
  put kLeft (w8 rec_ (sf sBonded)), must 744 (ne (at_ kAmount) 0), must 744 (le (at_ kAmount) (at_ kLeft)),
  need 745 [eq (at_ kAmount) (at_ kLeft), .mk .ge (at_ kLeft - at_ kAmount) (field vlt vMinBond)],
  -- What stands behind goes down first: the account that has it may be this one.
  stand (acct 3) (at_ kLeft) (at_ kLeft - at_ kAmount),
  .st .b8 rec_ (sf sBonded) (at_ kLeft - at_ kAmount),
  must 746 (le (at_ kAmount) (.lit 0xffffffffffffffff - w8 rec_ (sf sUnbonding))), .st .b8 rec_ (sf sUnbonding) (w8 rec_ (sf sUnbonding) + at_ kAmount),
  releasedAfter, .st .b8 rec_ (sf sRelease) (at_ kUntil),
  pages 4 0, enter 4 (at_ kLeft) (w8 rec_ (sf sBonded))]

def releaseKs : List Nat := [0, 1, 2, 3, 4, 6]
def releaseApart := pairs releaseKs []
/-- What waited out its window goes to the account that the staker named, whoever sends this. One without a stake gives its place up, and has the rent of its record back. Accounts: staker, vault, its record, the
account it named, the vault's tokens, token program, the page of leaves above its place, and the accounts of those it stood behind. -/
def release : Stm := .all [
  must 750 (le 7 (at_ countAt)), apart 752 releaseApart, must 751 (eq ixl 1), put kVault (acct 1), put kRecord (acct 2), isVault vlt, notOurs 749 (acct 3), notOurs 749 (acct 4),
  isStaker rec_, .call fClear, same 753 32 rec_ (acct 0) (sf sKey) aKey, same 754 32 rec_ (acct 3) (sf sPayout) aKey, isBonds 755 (acct 4),
  put kAmount (w8 rec_ (sf sUnbonding)), must 756 (eq (w1 rec_ (sf sConvicted)) 0), need 757 [ne (at_ kAmount) 0, eq (w8 rec_ (sf sBonded)) 0],
  clock, must 758 (lt (w8 rec_ (sf sRelease)) slotNow), .st .b8 rec_ (sf sUnbonding) 0,
  .unless (eq (at_ kAmount) 0) <| token tTransfer (acct 4) (acct 3) vlt (at_ kAmount) true,
  .unless (ne (w8 rec_ (sf sBonded)) 0) <| .all [
    put kPlace (w4 rec_ (sf sPlace)), put kMake 0, page 0 (acct 6), giveUp (acct 6), close rec_ (acct 0)]]

/-! ## What was signed -/

/-- Where the signatures of the instruction whose number is byte `i` of the data begin, and how many there are. -/
def signatures (i : Nat) : List Stm :=
  let sysd := at_ wSys + lit aData
  [isKey 122 (at_ wSys) aKey instructionsKey, must 123 (lt (w1 ixd i) (w2 sysd)),
   put wData (sysd + w2 (sysd + .bin .lsh (w1 ixd i) 1) 2), put wData (at_ wData + 2 + w2 (at_ wData) * 33), isKey 124 (at_ wData) 0 ed25519Key,
   put wLen (w2 (at_ wData) 32), put wData (at_ wData + 34), must 125 (ne (at_ wLen) 0), put wCount (w1 (at_ wData)), must 126 (le (2 + at_ wCount * 14) (at_ wLen)),
   put wI 0, put wEntry (at_ wData + 2)]
/-- A field of the signature at `wEntry`: 2 is where its key is, 4 where what it signed is and 5 how long that is. -/
def sigWord (k : Nat) : E := w2 (at_ wEntry) (2 * k)
/-- All of it is in this instruction. -/
def sigHere : List Stm := [
  must 127 (eq (sigWord 1) 0xffff), must 127 (eq (sigWord 3) 0xffff), must 127 (eq (sigWord 6) 0xffff),
  must 128 (le (sigWord 2 + 32) (at_ wLen)), must 128 (le (sigWord 4 + sigWord 5) (at_ wLen))]
def sigNext : List Stm := [put wEntry (at_ wEntry + 14), put wI (at_ wI + 1)]

/-! ## The chain of certified statements -/

/-- A statement: its tag, the vault, its number, the name of the one before, the slot and the digest. -/
def finalLen := 120
def nNumber := 40
def nBefore := 48
def nSlot := 80
def nDigest := 88
def finalTag : UInt64 := word "SSQFINL1"

/-- The number of the epoch that the slots of `slot` are drawn with, at `kQuot`: the one before its own (`certified_with`). -/
def drawnWith (slot : E) : Stm := .all [quot slot (lit epochSlots), .unless (eq (at_ kQuot) 0) <| put kQuot (at_ kQuot - 1)]

/-- What the staker at `kRecord` weighed when the epoch `kTable` began, at `kWeight`: nothing when it was convicted since. -/
def weightThen : Stm := .all [
  put kWeight (w8 rec_ (sf sBehind)), .unless (ne (w8 rec_ (sf sBonded)) 0) <| put kWeight 0,
  .unless (.mk .ge (at_ kTable) (w8 rec_ (sf sBegun))) <| .all [
    need 760 [eq (w1 rec_ (sf sConvicted)) 1, le (w8 rec_ (sf sBegun) - at_ kTable) 4], put kWeight (w8 (rec_ + .bin .lsh (.bin .and (at_ kTable) 3) 3) (sf sWeights))],
  .unless (eq (w1 rec_ (sf sConvicted)) 0) <| put kWeight 0]

/-- What is left of the table of the epoch `kTable`, at `kLeft`: its total without the weight of those convicted since. -/
def leftThen : Stm :=
  let i : E := .bin .and (at_ kTable) 3
  .all [
    put kLeft (field vlt vStaked),
    .unless (.mk .ge (at_ kTable) (field vlt vEpochs)) <| .all [
      must 761 (le (field vlt vEpochs - at_ kTable) 4), put kLeft (w8 (vlt + times40 i) (sf (vSnaps + 32))), put kN (w8 (vlt + .bin .lsh i 3) (sf vConvicted)),
      must 762 (le (at_ kN) (at_ kLeft)), put kLeft (at_ kLeft - at_ kN)]]

/-- The key at `kPrev` is below the one of the record, by its bytes from the first on. -/
def ascends : Stm := .all [
  put kLess 0,
  .all <| (List.range 4).map fun i => .unless (ne (at_ kLess) 0) <| .unless (eq (w8 (at_ kPrev) (8 * i)) (w8 rec_ (sf sKey + 8 * i))) <| .all [
    put kLess 2, .unless (.mk .ge (be64 (at_ kPrev) (8 * i)) (be64 rec_ (sf sKey + 8 * i))) <| put kLess 1],
  must 763 (eq (at_ kLess) 1)]

/-- One signature more, by the staker whose account is the next, of the statement in the data. -/
def signer_ : Stm := .all <| sigHere ++ [
  must 764 (eq (sigWord 5) (lit finalLen)), same 765 finalLen (at_ wData + sigWord 4) ixd 0 2,
  must 766 (lt (at_ wI + 2) (at_ countAt)), put kRecord (w8 (lit table + .bin .lsh (at_ wI + 2) 3)), isStaker rec_, same 767 32 (at_ wData + sigWord 2) rec_ 0 (sf sKey),
  .unless (eq (at_ kPrev) 0) ascends, put kPrev (rec_ + lit (sf sKey)),
  weightThen, must 768 (le (at_ kWeight) (.lit 0xffffffffffffffff - at_ kSigned)), put kSigned (at_ kSigned + at_ kWeight)] ++ sigNext

/-- The statement in the data goes on from the vault's last, and may be taken now: its slot has come, it is not too far ahead of the settled batches, and the time of its table is not over. -/
def follows : Stm :=
  let f := ixd + 2
  .all [
    must 770 (eq (w8 f) (.lit finalTag)), same 771 32 f vlt 8 aKey, must 772 (ne (field vlt vFinal) (.lit 0xffffffffffffffff)), must 772 (eq (w8 f nNumber) (field vlt vFinal + 1)),
    put kName (.lit finalTag), hash (lit kLeaf) [(lit kName, 8), (vlt + lit aKey, 32), (vlt + lit (sf vFinal), 80)], same 773 32 f (lit kLeaf) nBefore 0,
    must 774 (lt (field vlt (vFinal + 40)) (w8 f nSlot)),
    must 775 (le (w8 f nSlot) (slotNow - field vlt vGenesis)), must 775 (le (w8 f nSlot * field vlt vSlotLen) (slotNow - field vlt vGenesis)),
    must 776 (le (w8 f nNumber) (field vlt vSeq + 128)),
    need 777 [lt (at_ kEpoch) (at_ kTable), lt (at_ kEpoch - at_ kTable) 3]]

/-- More than two thirds: `2 * left < 3 * signed`, without a product. -/
def twoThirds : Stm := .unless (lt (at_ kLeft) (at_ kSigned)) <| .all [
  put kN (at_ kLeft - at_ kSigned), must 778 (lt (at_ kN) (at_ kSigned)), must 778 (lt (at_ kN) (at_ kSigned - at_ kN))]

/-- The next certified statement (`Certify.Takes`): signed by stakers behind whom stood more than two thirds of what is left of the table by which it is measured. Data: which instruction has the signatures, the
statement. Accounts: vault, instructions sysvar, the records of those who signed, in the order of the signatures, which is that of their keys.

Without data, and with the vault alone: the time of the table is over, and the next statement is certified by that of these days. -/
def certify : Stm := .all [
  must 780 (le 1 (at_ countAt)), put kVault (acct 0), isLive vlt, must 781 (eq (noBody vlt (sf vCommittee)) 0),
  .call fEpochs, must 782 (ne (at_ kNext) 0), put kEpoch (at_ kNext - 1), put kTable (field vlt vTableEpoch),
  .unless (ne ixl 1) <| .all [
    must 783 (eq (at_ countAt) 1), must 784 (le (at_ kTable) (at_ kEpoch)), must 784 (le 3 (at_ kEpoch - at_ kTable)),
    put kTable (at_ kEpoch - 1), .st .b8 vlt (sf vTableEpoch) (at_ kTable),
    put kAt (vlt + .bin .lsh (.bin .and (at_ kTable) 3) 4), .st .b8 (at_ kAt) (sf vRenewed) (field vlt vFinal + 1), .st .b8 (at_ kAt) (sf (vRenewed + 8)) (at_ kTable)],
  .unless (eq ixl 1) <| .all [
    must 785 (le 2 (at_ countAt)), must 786 (eq ixl (lit (2 + finalLen))), follows, leftThen,
    put wSys (acct 1), .all (signatures 1), put kSigned 0, put kPrev 0,
    .unless (eq (at_ wCount) 0) <| .loop signer_ (lt (at_ wI) (at_ wCount)),
    must 787 (eq (at_ wCount + 2) (at_ countAt)), twoThirds,
    -- Its digest is kept for the batch that it is of.
    copy 32 (vlt + .bin .lsh (.bin .and (w8 ixd (2 + nNumber) - 1) 255) 5) ixd (sf (vEntries + 1)) (2 + nDigest),
    drawnWith (w8 ixd (2 + nSlot)), .unless (le (at_ kQuot) (at_ kTable)) <| .st .b8 vlt (sf vTableEpoch) (at_ kQuot),
    copy 80 vlt ixd (sf vFinal) (2 + nNumber)]]

/-! ## Convictions -/

def said (i : Nat) : E := at_ (kSaid + 16 * i)
def saidLen (i : Nat) : E := at_ (kSaid + 16 * i + 8)
def blockTag : UInt64 := word "SSQBLOK1"
def promiseTag : UInt64 := word "SSQPREC2"
def stripTag : UInt64 := word "SSQSTRP1"

/-- What the staker signed, one or two things, each naming the vault. -/
def heard : Stm := .all <| sigHere ++ [
  must 790 (lt (at_ wI) 2), same 791 32 (at_ wData + sigWord 2) rec_ 0 (sf sKey), must 792 (le 40 (sigWord 5)), same 793 32 (at_ wData + sigWord 4) vlt 8 aKey,
  put kAt (.bin .lsh (at_ wI) 4), .st .b8 (lit kSaid + at_ kAt) 0 (at_ wData + sigWord 4), .st .b8 (lit kSaid + at_ kAt) 8 (sigWord 5)] ++ sigNext

/-- Two statements after the one in the data, both measured by the table of the epoch at `kEpoch`, in the time in which one is found liable for that. -/
def measured : Stm :=
  let b := ixd + 2
  .all [
    must 800 (eq ixl (lit (2 + finalLen + 8))), must 801 (eq (w8 b) (.lit finalTag)), same 802 32 b vlt 8 aKey, put kEpoch (w8 b finalLen), must 803 (lt (at_ kEpoch) (at_ kNext)),
    hash (lit kLeaf) [(b, lit finalLen)], must 804 (ne (w8 b nNumber) (.lit 0xffffffffffffffff)),
    .all <| [0, 1].map fun i => .all [
      must 805 (eq (saidLen i) (lit finalLen)), must 805 (eq (w8 (said i)) (.lit finalTag)), must 806 (eq (w8 (said i) nNumber) (w8 b nNumber + 1)), same 806 32 (said i) (lit kLeaf) nBefore 0,
      must 806 (lt (w8 b nSlot) (w8 (said i) nSlot))],
    differ 807 finalLen (said 0) (said 1),
    -- By the table of its own days, or by a later one that was taken up there.
    drawnWith (w8 b nSlot),
    .unless (eq (at_ kEpoch) (at_ kQuot)) <| .all [
      must 808 (lt (at_ kQuot) (at_ kEpoch)), put kAt (vlt + .bin .lsh (.bin .and (at_ kEpoch) 3) 4), must 808 (ne (w8 (at_ kAt) (sf vRenewed)) 0),
      must 808 (le (w8 (at_ kAt) (sf vRenewed)) (w8 b nNumber + 1)), must 808 (eq (w8 (at_ kAt) (sf (vRenewed + 8))) (at_ kEpoch))],
    put kUntil (field vlt vGenesis + (at_ kEpoch + 3) * at_ kEpochLen), addTo kUntil (field vlt vUnbond), must 809 (le slotNow (at_ kUntil))]

/-- Two that cannot both be kept: blocks for one slot, promises for one slot or one number, statements of one number. -/
def conflicting : Stm :=
  let a := said 0
  let b := said 1
  .all [
    must 810 (eq (saidLen 0) (saidLen 1)), must 810 (eq (w8 a) (w8 b)),
    need 811 [eq (w8 a) (.lit blockTag), eq (w8 a) (.lit promiseTag), eq (w8 a) (.lit finalTag)],
    .unless (ne (w8 a) (.lit blockTag)) <| .all [must 812 (eq (saidLen 0) 80), must 812 (eq (w8 a 40) (w8 b 40)), differ 812 32 a b 48 48],
    .unless (ne (w8 a) (.lit promiseTag)) <| .all [must 813 (eq (saidLen 0) 88), need 813 [eq (w8 a 40) (w8 b 40), eq (w8 a 48) (w8 b 48)], differ 813 32 a b 56 56],
    .unless (ne (w8 a) (.lit finalTag)) <| .all [must 814 (eq (saidLen 0) (lit finalLen)), must 814 (eq (w8 a nNumber) (w8 b nNumber)), differ 814 finalLen a b]]

/-- A promise that this chain has seen broken: another batch settled at its number, of the last 256 (`settled_digest`). -/
def broken : Stm :=
  let a := said 0
  .all [
    must 820 (eq (saidLen 0) 88), must 820 (eq (w8 a) (.lit promiseTag)), must 821 (lt (w8 a 48) (field vlt vSeq)),
    put kN (field vlt vFinal), .unless (le (field vlt vSeq) (at_ kN)) <| put kN (field vlt vSeq),
    .unless (lt (at_ kN) 256) <| must 822 (le (at_ kN - 256) (w8 a 48)),
    differ 823 32 (vlt + .bin .lsh (.bin .and (w8 a 48) 255) 5) a (sf (vEntries + 1)) 56]

/-- A strip that is not the header's: its root has another leaf there, by the path in the data (`Strip::false_by`). A node is of its children, its tree, its level and its place. -/
def falseStrip : Stm :=
  let a := said 0
  let shown := ixl - 2
  let lane (i : Nat) (v : E) : Stm := .st .b8 (lit lanes) (8 * i) v
  .all [
    must 830 (eq (saidLen 0) 160), must 830 (eq (w8 a) (.lit stripTag)), must 831 (lt (w8 a 48) 256), must 831 (lt (w8 a 56) (.lit 0x100000000000000)),
    quot shown 48, must 832 (eq (at_ kRem) 0), must 832 (ne (at_ kQuot) 0), must 832 (le (at_ kQuot) 25), put kCount (at_ kQuot - 1),
    differ 833 48 ixd a 2 112, must 834 (eq (.bin .rsh (w8 a 56) (at_ kCount)) 0),
    copy 48 (lit kLeaf) ixd 0 2, put kPath (ixd + 50), put kI 0,
    .unless (eq (at_ kCount) 0) <| .loop (.all [
      clearFrom 12,
      .unless (ne (.bin .and (.bin .rsh (w8 a 56) (at_ kI)) 1) 0) <| copy 48 (lit lanes) (lit kLeaf) ++ copy 48 (lit lanes) (at_ kPath) 48,
      .unless (eq (.bin .and (.bin .rsh (w8 a 56) (at_ kI)) 1) 0) <| copy 48 (lit lanes) (at_ kPath) ++ copy 48 (lit lanes) (lit kLeaf) 48,
      lane 12 (w8 a 48), lane 13 (at_ kI + 1), lane 14 (.bin .rsh (w8 a 56) (at_ kI + 1)), lane 15 0x1B, lane 16 (.lit 0x8000000000000000), .call fPermute,
      copy 48 (lit kLeaf) (lit lanes), put kPath (at_ kPath + 48), put kI (at_ kI + 1)]) (lt (at_ kI) (at_ kCount)),
    same 835 48 (lit kLeaf) a 0 64]

def slashKs : List Nat := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11]
def slashApart := pairs slashKs [1, 2]
/-- A staker is convicted of what it signed (`judge`): all it has at risk is taken, nine tenths of it burnt. For two statements, with the one that they follow and the epoch of a table that measures what follows
it, the staker is found liable for that table, once for each, one that is convicted already too. Data: which instruction has the signatures, then for a strip the leaf and its path, or for two statements that one and
that epoch. Accounts: vault, its record, that of the staker it stands behind, the vault's tokens, their mint, the bounty's, token program, instructions sysvar, its four pages. -/
def slash : Stm := .all [
  must 840 (eq (at_ countAt) 12), apart 845 slashApart, must 841 (le 2 ixl), put kVault (acct 0), put kRecord (acct 1), isVault vlt, isStaker rec_, spends 3,
  put wSys (acct 7), .all (signatures 1), must 842 (ne (at_ wCount) 0), .loop heard (lt (at_ wI) (at_ wCount)), .call fEpochs,
  put kTable 0,
  .unless (ne (at_ wCount) 2) <| .all [
    .unless (ne ixl 2) conflicting,
    .unless (eq ixl 2) <| measured ++ put kTable 1],
  .unless (ne (at_ wCount) 1) <| .all [.unless (ne ixl 2) broken, .unless (eq ixl 2) falseStrip],
  must 843 (le (w8 rec_ (sf sBonded)) (.lit 0xffffffffffffffff - w8 rec_ (sf sUnbonding))), put kAmount (w8 rec_ (sf sBonded) + w8 rec_ (sf sUnbonding)),
  need 844 [ne (at_ kAmount) 0, eq (at_ kTable) 1],
  .unless (ne (w1 rec_ (sf sConvicted)) 0) <| .all [
    put kPlace (w4 rec_ (sf sPlace)), pages 8 0, .call fSpend,
    put kLeft (w8 rec_ (sf sBonded)), weigh rec_, stand (acct 2) (at_ kLeft) 0,
    .st .b1 rec_ (sf sConvicted) 1, .st .b8 rec_ (sf sConvictedIn) 0, .unless (eq (at_ kNext) 0) <| .st .b8 rec_ (sf sConvictedIn) (at_ kNext - 1),
    .st .b8 rec_ (sf sBonded) 0, .st .b8 rec_ (sf sUnbonding) 0,
    giveUp (acct 8), enter 8 (at_ kLeft) 0,
    -- What it weighed in each table that the vault keeps is no part of what a certificate by it is measured against.
    put kN (field vlt vEpochs),
    .all <| (List.range 4).map fun i =>
      let e : E := .bin .and (at_ kN - lit (i + 1)) 3
      let at_e : E := vlt + .bin .lsh e 3
      let w : E := w8 (rec_ + .bin .lsh e 3) (sf sWeights)
      .unless (lt (at_ kN) (lit (i + 1))) <| .all [
        must 846 (le w (.lit 0xffffffffffffffff - w8 at_e (sf vConvicted))), .st .b8 at_e (sf vConvicted) (w8 at_e (sf vConvicted) + w)]],
  .unless (ne (at_ kTable) 1) <|
    let i : E := w8 rec_ (sf sConvictedIn) - at_ kEpoch
    .all [
      must 847 (le (at_ kEpoch) (w8 rec_ (sf sConvictedIn))), must 847 (lt i 4), must 848 (eq (.bin .and (.bin .rsh (w1 rec_ (sf sLiable)) i) 1) 0),
      must 849 (ne (w8 (rec_ + .bin .lsh (.bin .and (at_ kEpoch) 3) 3) (sf sWeights)) 0), .st .b1 rec_ (sf sLiable) (.bin .or (w1 rec_ (sf sLiable)) (.bin .lsh 1 i))]]

def shareKs : List Nat := [0, 1, 3, 4, 5, 6, 8, 9, 10, 11]
def shareApart := pairs shareKs [1, 3]
/-- What stood behind a staker in a table by which it signed two statements of one number is taken from the stake that stood there, of what is in the table first (`Vault.take`). Accounts: vault, the record of the
stake, that of the convicted staker, that of whom the stake stands behind now, the vault's tokens, their mint, the bounty's, token program, and the four pages above the stake's place. -/
def share : Stm := .all [
  must 850 (eq (at_ countAt) 12), apart 853 shareApart, must 851 (eq ixl 1), put kVault (acct 0), put kRecord (acct 1), isVault vlt, spends 4, isStaker (acct 2), isStaker rec_,
  .call fEpochs, weigh rec_, put kGuilty (acct 2), .call fOwed, must 852 (ne (at_ kOwed) 0), put kAmount (at_ kOwed),
  put kLeft (w8 rec_ (sf sBonded)), put kTaken (at_ kAmount), .unless (le (at_ kAmount) (at_ kLeft)) <| put kTaken (at_ kLeft), put kFound (at_ kLeft - at_ kTaken),
  .call fSpend,
  .unless (eq (at_ kFound) (at_ kLeft)) <| .all [
    stand (acct 3) (at_ kLeft) (at_ kFound), releasedAfter, .unless (le (at_ kUntil) (w8 rec_ (sf sRelease))) <| .st .b8 rec_ (sf sRelease) (at_ kUntil)],
  -- The stake that stood elsewhere, or then, is the same stake: that much less is owed for it.
  .all <| (List.range 4).map fun i =>
    let o := sf (sStood + stoodLen * i + 40)
    .all [put kN 0, .unless (le (w8 rec_ o) (at_ kAmount)) <| put kN (w8 rec_ o - at_ kAmount), .st .b8 rec_ o (at_ kN)],
  .st .b8 rec_ (sf sBonded) (at_ kFound), .st .b8 rec_ (sf sUnbonding) (w8 rec_ (sf sUnbonding) - (at_ kAmount - (at_ kLeft - at_ kFound))),
  .unless (eq (at_ kFound) (at_ kLeft)) <| .all [put kPlace (w4 rec_ (sf sPlace)), pages 8 0, enter 8 (at_ kLeft) (at_ kFound)]]

/-! ## In the program -/

/-- The functions, by their numbers from `fQuot` on. -/
def functions : List Stm := [quotF, epochsF, stakerF, weighF, standF, owedF, clearF, pageF, layerF, enterF, spendF]
def instructions : List (Nat × Stm) := [(opBond, bond), (opUnbond, unbond), (opRelease, release), (opSlash, slash), (opCertify, certify), (opShare, share)]
example : fQuot + functions.length = fSpend + 1 := by decide

end SolanaLift.Vault.Stakers
