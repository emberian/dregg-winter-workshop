-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Rows

/-!
# One SPL Token or Token-2022 transfer's conservation as word rows

`partialConservationStep`, a word circuit of 94 words and 85 AND rows, for the conservation section
of a Solana slot receipt (`panzk-zkvm`'s `solana_slot::partial_zk`). One step covers a `Transfer` or
`TransferChecked` of either program, by the source's owner or its delegate, between two accounts or
from one to itself, of wrapped SOL (SPL Token only) or not, with a fee withheld at the destination
(Token-2022 only).

* `partialConservationRows_sound`: a trace that satisfies the rows is a `PartialConservation`;
  `partialConservationRows_complete`: from the 65 port words of one, `solveTrace` satisfies them.
* `feeTransfer_conserves`: one such trace.
* `runs_conserve`: over steps that each start where the one before left its accounts, the tokens held
  and withheld, and the lamports, of the accounts do not change.

## Where the port words come from

The circuit reads 65 words (`0 .. 64`) and knows nothing of their source. The receiver
(`PartialExecProof::verify`, Rust, not modelled here) takes them so:
* the accounts' addresses, mints, owners, programs, states, delegation, native tag, balances,
  withheld fee and lamports before the step: from the account's image before the slot, opened
  against the bank step's commitment, or from the step before on that account;
* the values after the step: chained to the next step on the account, and at the last to its image
  after the slot;
* the authority: the key of a signature the receipt verified; the gross amount, `isCheckedW` and
  `ixDecW`: the signed instruction, when the step names one;
* `mintDecW`: nothing. The mint account is not opened, so `checkedDecimals` relates the
  instruction's decimals to a word the prover chose; and `feeAmtW` is bound by `feeSplit` and
  `withheldCredit`, not to the rate of the mint's `TransferFeeConfig`.
-/

namespace SolanaLift
namespace PartialConservation

open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound PanZk.Solana
open PanZk.Zkvm.CyclePayment (addRows addRows_iff)

set_option autoImplicit false

/-- `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`, base58-decoded (32 bytes). -/
def token2022Id : Bytes :=
  [0x06, 0xdd, 0xf6, 0xe1, 0xee, 0x75, 0x8f, 0xde, 0x18, 0x42, 0x5d, 0xbc, 0xe4, 0x6c, 0xcd, 0xda,
   0xb6, 0x1a, 0xfc, 0x4d, 0x83, 0xb9, 0x0d, 0x27, 0xfe, 0xbd, 0xf9, 0x28, 0xd8, 0xa1, 0x8b, 0xfc]

def splProgramWord (i : Nat) : Word := Transfer.programWord i
def token2022Word (i : Nat) : Word := Transfer.leWord token2022Id i

-- Given / public port words (0 .. 64):
scoped notation "srcKeyW"          => (0 : Nat)  -- 0..3: source account address (32 B)
scoped notation "dstKeyW"          => (4 : Nat)  -- 4..7: destination account address (32 B)
scoped notation "srcMintW"         => (8 : Nat)  -- 8..11: source mint (32 B, pre image)
scoped notation "srcOwnerW"        => (12 : Nat) -- 12..15: source owner (32 B, pre image)
scoped notation "srcBalPreW"       => (16 : Nat) -- source pre-transfer balance
scoped notation "srcDelTagW"       => (17 : Nat) -- source pre-transfer delegate COption tag (0 or 1)
scoped notation "srcDelW"          => (18 : Nat) -- 18..21: source pre-transfer delegate (32 B)
scoped notation "srcStateW"        => (22 : Nat) -- source state byte (1 = Initialized)
scoped notation "srcDelAmtPreW"    => (23 : Nat) -- source pre-transfer delegated_amount
scoped notation "srcProgW"         => (24 : Nat) -- 24..27: source owning program (32 B)
scoped notation "srcLampPreW"      => (28 : Nat) -- source pre-transfer lamports (>= 1)
scoped notation "dstMintW"         => (29 : Nat) -- 29..32: destination mint (32 B)
scoped notation "dstBalPreW"       => (33 : Nat) -- destination pre-transfer balance
scoped notation "dstStateW"        => (34 : Nat) -- destination state byte (1 = Initialized)
scoped notation "dstWithheldPreW"  => (35 : Nat) -- destination pre-transfer Token-2022 withheld_amount
scoped notation "dstProgW"         => (36 : Nat) -- 36..39: destination owning program (32 B)
scoped notation "dstLampPreW"      => (40 : Nat) -- destination pre-transfer lamports (>= 1)
scoped notation "mintKeyW"         => (41 : Nat) -- 41..44: expected mint address (32 B)
scoped notation "mintDecW"         => (45 : Nat) -- mint decimals byte (< 256)
scoped notation "ixDecW"           => (46 : Nat) -- instruction decimals byte
scoped notation "isCheckedW"       => (47 : Nat) -- 1 = TransferChecked, 0 = Transfer
scoped notation "isToken2022W"     => (48 : Nat) -- 0 = SPL Token, 1 = Token-2022
scoped notation "useDelegateW"     => (49 : Nat) -- 0 = owner authority, 1 = delegate authority
scoped notation "isNativeW"        => (50 : Nat) -- 0 = non-native token, 1 = wrapped native SOL
scoped notation "isSelfW"          => (51 : Nat) -- 0 = distinct accounts, 1 = self-transfer (srcKey = dstKey)
scoped notation "authW"            => (52 : Nat) -- 52..55: verified Ed25519 signer pubkey (32 B)
scoped notation "grossAmtW"        => (56 : Nat) -- instruction gross amount
scoped notation "netAmtW"          => (57 : Nat) -- net amount credited to destination
scoped notation "feeAmtW"          => (58 : Nat) -- withheld transfer fee (0 on SPL Token / WSOL)
scoped notation "srcBalPostW"      => (59 : Nat) -- source post-transfer balance
scoped notation "srcDelAmtPostW"   => (60 : Nat) -- source post-transfer delegated_amount
scoped notation "dstBalPostW"      => (61 : Nat) -- destination post-transfer balance
scoped notation "dstWithheldPostW" => (62 : Nat) -- destination post-transfer Token-2022 withheld_amount
scoped notation "srcLampPostW"     => (63 : Nat) -- source post-transfer lamports (>= 1)
scoped notation "dstLampPostW"     => (64 : Nat) -- destination post-transfer lamports (>= 1)

-- Solved helper words (65 .. 93):
scoped notation "oneW"                 => (65 : Nat)
scoped notation "srcLampPreMinusOneW"  => (66 : Nat)
scoped notation "dstLampPreMinusOneW"  => (67 : Nat)
scoped notation "srcLampPostMinusOneW" => (68 : Nat)
scoped notation "dstLampPostMinusOneW" => (69 : Nat)
scoped notation "t22MsbW"              => (70 : Nat)
scoped notation "t22MaskW"             => (71 : Nat)
scoped notation "chkMsbW"              => (72 : Nat)
scoped notation "chkMaskW"             => (73 : Nat)
scoped notation "delMsbW"              => (74 : Nat)
scoped notation "delMaskW"             => (75 : Nat)
scoped notation "natMsbW"              => (76 : Nat)
scoped notation "natMaskW"             => (77 : Nat)
scoped notation "selfMsbW"             => (78 : Nat)
scoped notation "selfMaskW"            => (79 : Nat)
scoped notation "d01W"                 => (80 : Nat)
scoped notation "d23W"                 => (81 : Nat)
scoped notation "keyDiffW"             => (82 : Nat)
scoped notation "nzKeyW"               => (83 : Nat)
scoped notation "nzKeyMinusOneW"       => (84 : Nat)
scoped notation "effGrossW"            => (85 : Nat)
scoped notation "effNetW"              => (86 : Nat)
scoped notation "effFeeW"              => (87 : Nat)
scoped notation "balRemW"              => (88 : Nat)
scoped notation "delReqW"              => (89 : Nat)
scoped notation "delRemW"              => (90 : Nat)
scoped notation "delSpendW"            => (91 : Nat)
scoped notation "lampDebitW"           => (92 : Nat)
scoped notation "lampCreditW"          => (93 : Nat)

private def wd (i : Nat) : WordLin := WordLin.word i
private def notMask (m : Nat) : WordLin := (wd m).xor (WordLin.const (BitVec.allOnes 64))

/-- Enforce `out = a ||| b` via `(a &&& b) = out ^^^ a ^^^ b`. -/
def orLinRow (a b : WordLin) (out : Nat) : WordAndRow :=
  ⟨a, b, ((wd out).xor a).xor b⟩

/-- Enforce `w b ∈ {0, 1}` and materialize `msb = b <<< 63` and `mask = msb.sshiftRight 63`
    (`0#64` when `b = 0`, `BitVec.allOnes 64` when `b = 1`). -/
def bitMaskRows (b msb mask : Nat) : List WordAndRow :=
  [⟨wd b, (wd b).xor (WordLin.const 1#64), WordLin.const 0#64⟩,
   WordAndRow.eqLin (wd msb) (WordLin.shift b (.sll 63)),
   WordAndRow.eqLin (wd mask) (WordLin.shift msb (.sar 63))]

/-- Liveness of pre- and post-transfer lamports (`>= 1` on both endpoints). -/
def livenessRows : List WordAndRow :=
  [WordAndRow.eqLin (wd oneW) (WordLin.const 1#64)] ++
  addRows srcLampPreMinusOneW oneW srcLampPreW ++
  addRows dstLampPreMinusOneW oneW dstLampPreW ++
  addRows srcLampPostMinusOneW oneW srcLampPostW ++
  addRows dstLampPostMinusOneW oneW dstLampPostW

/-- Exact bidirectional check of `isSelfW = 1 ↔ srcKey = dstKey` plus self-transfer pre-image agreement. -/
def selfKeyRows : List WordAndRow :=
  [orLinRow ((wd (srcKeyW + 0)).xor (wd (dstKeyW + 0)))
            ((wd (srcKeyW + 1)).xor (wd (dstKeyW + 1))) d01W,
   orLinRow ((wd (srcKeyW + 2)).xor (wd (dstKeyW + 2)))
            ((wd (srcKeyW + 3)).xor (wd (dstKeyW + 3))) d23W,
   orLinRow (wd d01W) (wd d23W) keyDiffW,
   ⟨wd selfMaskW, wd keyDiffW, WordLin.const 0#64⟩,
   orLinRow (wd keyDiffW) (wd isSelfW) nzKeyW,
   ⟨wd selfMaskW, (wd dstBalPreW).xor (wd srcBalPreW), WordLin.const 0#64⟩,
   ⟨wd selfMaskW, (wd dstLampPreW).xor (wd srcLampPreW), WordLin.const 0#64⟩] ++
  addRows nzKeyMinusOneW oneW nzKeyW

/-- Program ownership, initialized account states, mint/decimals binding, and WSOL fee/program guards. -/
def metadataRows : List WordAndRow :=
  (List.range 4).map (fun i =>
    ⟨wd t22MaskW, WordLin.const (splProgramWord i ^^^ token2022Word i),
     (wd (srcProgW + i)).xor (WordLin.const (splProgramWord i))⟩) ++
  (List.range 4).map (fun i => WordAndRow.eqLin (wd (dstProgW + i)) (wd (srcProgW + i))) ++
  [⟨notMask t22MaskW, wd feeAmtW, WordLin.const 0#64⟩,
   ⟨wd natMaskW, wd isToken2022W, WordLin.const 0#64⟩,
   WordAndRow.eqLin (wd srcStateW) (WordLin.const 1#64),
   WordAndRow.eqLin (wd dstStateW) (WordLin.const 1#64)] ++
  (List.range 4).map (fun i => WordAndRow.eqLin (wd (srcMintW + i)) (wd (mintKeyW + i))) ++
  (List.range 4).map (fun i => WordAndRow.eqLin (wd (dstMintW + i)) (wd (mintKeyW + i))) ++
  [⟨wd mintDecW, WordLin.const 0xffffffffffffff00#64, WordLin.const 0#64⟩,
   ⟨wd chkMaskW, (wd ixDecW).xor (wd mintDecW), WordLin.const 0#64⟩]

/-- Cryptographic Ed25519 signer authority (owner or active delegate) and delegate allowance accounting. -/
def authorityRows : List WordAndRow :=
  (List.range 4).map (fun i =>
    ⟨wd delMaskW, (wd (srcOwnerW + i)).xor (wd (srcDelW + i)),
     (wd (authW + i)).xor (wd (srcOwnerW + i))⟩) ++
  [⟨wd delMaskW, (wd srcDelTagW).xor (WordLin.const 1#64), WordLin.const 0#64⟩,
   ⟨wd delMaskW, wd grossAmtW, wd delReqW⟩,
   ⟨wd delMaskW, wd effGrossW, wd delSpendW⟩] ++
  addRows delRemW delReqW srcDelAmtPreW ++
  addRows srcDelAmtPostW delSpendW srcDelAmtPreW

/-- Exact natural-number token, fee, and lamport conservation across distinct and self-transfers. -/
def balanceRows : List WordAndRow :=
  [⟨notMask selfMaskW, wd grossAmtW, wd effGrossW⟩,
   ⟨notMask selfMaskW, wd netAmtW, wd effNetW⟩,
   ⟨notMask selfMaskW, wd feeAmtW, wd effFeeW⟩,
   ⟨wd natMaskW, wd effGrossW, wd lampDebitW⟩,
   ⟨wd natMaskW, wd effNetW, wd lampCreditW⟩] ++
  addRows balRemW grossAmtW srcBalPreW ++
  addRows netAmtW feeAmtW grossAmtW ++
  addRows srcBalPostW effGrossW srcBalPreW ++
  addRows dstBalPreW effNetW dstBalPostW ++
  addRows dstWithheldPreW effFeeW dstWithheldPostW ++
  addRows srcLampPostW lampDebitW srcLampPreW ++
  addRows dstLampPreW lampCreditW dstLampPostW

/-- All 85 word-AND rows of one canonical SPL Token / Token-2022 conservation step. -/
def partialConservationRows : List WordAndRow :=
  livenessRows ++
  bitMaskRows isToken2022W t22MsbW t22MaskW ++
  bitMaskRows isCheckedW chkMsbW chkMaskW ++
  bitMaskRows useDelegateW delMsbW delMaskW ++
  bitMaskRows isNativeW natMsbW natMaskW ++
  bitMaskRows isSelfW selfMsbW selfMaskW ++
  selfKeyRows ++
  metadataRows ++
  authorityRows ++
  balanceRows

/-- Effective gross/net/fee deltas applied to balances (`0` on a self-transfer, raw amounts otherwise). -/
def effDelta (isSelf amt : Word) : Nat :=
  if isSelf = 1#64 then 0 else amt.toNat

/-- Total token supply tracked on the step's endpoints (counting the single account once on a self-transfer). -/
def stepEndpointSupplyPre (w : Nat → Word) : Nat :=
  if w isSelfW = 1#64 then
    (w srcBalPreW).toNat + (w dstWithheldPreW).toNat
  else
    (w srcBalPreW).toNat + (w dstBalPreW).toNat + (w dstWithheldPreW).toNat

def stepEndpointSupplyPost (w : Nat → Word) : Nat :=
  if w isSelfW = 1#64 then
    (w srcBalPostW).toNat + (w dstWithheldPostW).toNat
  else
    (w srcBalPostW).toNat + (w dstBalPostW).toNat + (w dstWithheldPostW).toNat

def stepEndpointLamportsPre (w : Nat → Word) : Nat :=
  if w isSelfW = 1#64 then (w srcLampPreW).toNat
  else (w srcLampPreW).toNat + (w dstLampPreW).toNat

def stepEndpointLamportsPost (w : Nat → Word) : Nat :=
  if w isSelfW = 1#64 then (w srcLampPostW).toNat
  else (w srcLampPostW).toNat + (w dstLampPostW).toNat

/-- What every satisfying trace establishes about the token transfer, its accounts, and its signer. -/
structure PartialConservation (w : Nat → Word) : Prop where
  srcPreLive : 1 ≤ (w srcLampPreW).toNat
  dstPreLive : 1 ≤ (w dstLampPreW).toNat
  srcPostLive : 1 ≤ (w srcLampPostW).toNat
  dstPostLive : 1 ≤ (w dstLampPostW).toNat
  token2022Bit : w isToken2022W = 0#64 ∨ w isToken2022W = 1#64
  checkedBit : w isCheckedW = 0#64 ∨ w isCheckedW = 1#64
  delegateBit : w useDelegateW = 0#64 ∨ w useDelegateW = 1#64
  nativeBit : w isNativeW = 0#64 ∨ w isNativeW = 1#64
  selfBit : w isSelfW = 0#64 ∨ w isSelfW = 1#64
  selfKeysEq : w isSelfW = 1#64 → ∀ i, i < 4 → w (srcKeyW + i) = w (dstKeyW + i)
  distinctKeysNe : w isSelfW = 0#64 → ∃ i, i < 4 ∧ w (srcKeyW + i) ≠ w (dstKeyW + i)
  selfPreAgree : w isSelfW = 1#64 → w dstBalPreW = w srcBalPreW ∧ w dstLampPreW = w srcLampPreW
  srcProgram : ∀ i, i < 4 →
    w (srcProgW + i) = (if w isToken2022W = 1#64 then token2022Word i else splProgramWord i)
  dstProgram : ∀ i, i < 4 → w (dstProgW + i) = w (srcProgW + i)
  splZeroFee : w isToken2022W = 0#64 → w feeAmtW = 0#64
  nativeIsSpl : w isNativeW = 1#64 → w isToken2022W = 0#64
  srcInitialized : w srcStateW = 1#64
  dstInitialized : w dstStateW = 1#64
  srcMint : ∀ i, i < 4 → w (srcMintW + i) = w (mintKeyW + i)
  dstMint : ∀ i, i < 4 → w (dstMintW + i) = w (mintKeyW + i)
  mintDecimalsByte : (w mintDecW).toNat < 256
  checkedDecimals : w isCheckedW = 1#64 → w ixDecW = w mintDecW
  ownerAuth : w useDelegateW = 0#64 → ∀ i, i < 4 → w (authW + i) = w (srcOwnerW + i)
  delegateAuth : w useDelegateW = 1#64 →
    w srcDelTagW = 1#64 ∧
    (∀ i, i < 4 → w (authW + i) = w (srcDelW + i)) ∧
    (w grossAmtW).toNat ≤ (w srcDelAmtPreW).toNat ∧
    (w srcDelAmtPostW).toNat + effDelta (w isSelfW) (w grossAmtW) = (w srcDelAmtPreW).toNat
  ownerDelFrame : w useDelegateW = 0#64 → w srcDelAmtPostW = w srcDelAmtPreW
  sufficientFunds : (w grossAmtW).toNat ≤ (w srcBalPreW).toNat
  feeSplit : (w netAmtW).toNat + (w feeAmtW).toNat = (w grossAmtW).toNat
  debit : (w srcBalPostW).toNat + effDelta (w isSelfW) (w grossAmtW) = (w srcBalPreW).toNat
  credit : (w dstBalPreW).toNat + effDelta (w isSelfW) (w netAmtW) = (w dstBalPostW).toNat
  withheldCredit : (w dstWithheldPreW).toNat + effDelta (w isSelfW) (w feeAmtW) = (w dstWithheldPostW).toNat
  nonNativeLamports : w isNativeW = 0#64 →
    w srcLampPostW = w srcLampPreW ∧ w dstLampPostW = w dstLampPreW
  nativeLamports : w isNativeW = 1#64 →
    (w srcLampPostW).toNat + effDelta (w isSelfW) (w grossAmtW) = (w srcLampPreW).toNat ∧
    (w dstLampPreW).toNat + effDelta (w isSelfW) (w netAmtW) = (w dstLampPostW).toNat
  /-- Exact token + withheld-fee conservation across both distinct transfers and self-transfers. -/
  totalConserved : stepEndpointSupplyPre w = stepEndpointSupplyPost w
  /-- Exact lamport conservation across both non-native tokens and wrapped native SOL (`WSOL`). -/
  lamportsConserved : stepEndpointLamportsPre w = stepEndpointLamportsPost w

private theorem eval_sll63 (v : Word) : (ShiftOp.sll 63).eval v = v <<< 63 := rfl
private theorem eval_sar63 (v : Word) : (ShiftOp.sar 63).eval v = v.sshiftRight 63 := rfl

private theorem allOnes_and_word (x : Word) : (BitVec.allOnes 64) &&& x = x := BitVec.allOnes_and
private theorem zero_ne_one : (0#64 : Word) ≠ 1#64 := by decide
private theorem mask_zero : (0#64 <<< 63 : Word).sshiftRight 63 = 0#64 := by decide
private theorem mask_one : (1#64 <<< 63 : Word).sshiftRight 63 = BitVec.allOnes 64 := by decide

private theorem bit_of_and_xor_one {x : Word} (h : x &&& (x ^^^ 1#64) = 0#64) :
    x = 0#64 ∨ x = 1#64 := by
  have high : ∀ i, 1 ≤ i → i < 64 → x.getLsbD i = false := by
    intro i hi1 hi64
    have bi := congrArg (fun z => z.getLsbD i) h
    have o0 : (1#64).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      have p2 : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hi1
        simpa using this
      have d0 : (1 % 18446744073709551616) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, d0]
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero, o0] using bi
  cases h0 : x.getLsbD 0 with
  | false =>
    left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases iz : i = 0
    · subst iz; simpa using h0
    · rw [high i (by omega) hi]; simp
  | true =>
    right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases iz : i = 0
    · subst iz; simpa using h0
    · have o0 : (1#64).getLsbD i = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
        have p2 : 2 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i by omega)
          simpa using this
        have d0 : (1 % 18446744073709551616) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, d0]
      rw [high i (by omega) hi, o0]

private theorem bitMaskRows_sound {b msb mask : Nat} {w : Nat → Word}
    (h : ∀ r ∈ bitMaskRows b msb mask, r.Sat w) :
    (w b = 0#64 ∧ w mask = 0#64) ∨ (w b = 1#64 ∧ w mask = BitVec.allOnes 64) := by
  rcases h with _
  have h0 := h _ (List.mem_cons_self ..)
  have h1 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [WordAndRow.sat_iff] at h0
  simp only [wd, WordLin.eval_word, WordLin.eval_xor, WordLin.eval_const] at h0
  rw [WordAndRow.sat_eqLin_iff] at h1 h2
  simp only [wd, WordLin.eval_word, WordLin.eval_shift, eval_sll63, eval_sar63] at h1 h2
  rcases bit_of_and_xor_one h0 with bz | bo
  · left
    refine ⟨bz, ?_⟩
    rw [h2, h1, bz]
    rfl
  · right
    refine ⟨bo, ?_⟩
    rw [h2, h1, bo]
    rfl

private theorem bitMaskRows_complete {b msb mask : Nat} {w : Nat → Word}
    (hb : w b = 0#64 ∨ w b = 1#64)
    (hmsb : w msb = w b <<< 63)
    (hmask : w mask = (w msb).sshiftRight 63) :
    ∀ r ∈ bitMaskRows b msb mask, r.Sat w := by
  intro r hr
  simp only [bitMaskRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [WordAndRow.sat_iff]
    simp only [wd, WordLin.eval_word, WordLin.eval_xor, WordLin.eval_const]
    rcases hb with bz | bo
    · rw [bz]; rfl
    · rw [bo]; rfl
  · rw [WordAndRow.sat_eqLin_iff]
    simp only [wd, WordLin.eval_word, WordLin.eval_shift, eval_sll63]
    exact hmsb
  · rw [WordAndRow.sat_eqLin_iff]
    simp only [wd, WordLin.eval_word, WordLin.eval_shift, eval_sar63]
    exact hmask

private theorem eq_of_xor_zero {a b : Word} (h : a ^^^ b = 0#64) : a = b := by
  have := congrArg (· ^^^ b) h
  simpa [BitVec.xor_assoc] using this

private theorem or_eq_and_xor_xor (a b : Word) : (a &&& b) ^^^ a ^^^ b = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem orLinRow_iff {a b : WordLin} {out : Nat} {w : Nat → Word} :
    (orLinRow a b out).Sat w ↔ w out = a.eval w ||| b.eval w := by
  rw [orLinRow, WordAndRow.sat_iff]
  simp only [wd, WordLin.eval_xor, WordLin.eval_word]
  constructor
  · intro h
    have h1 := congrArg (fun z => (z ^^^ a.eval w) ^^^ b.eval w) h
    have rhs : (((w out ^^^ a.eval w) ^^^ b.eval w) ^^^ a.eval w) ^^^ b.eval w = w out := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_xor]
      cases (w out).getLsbD i <;> cases (a.eval w).getLsbD i <;> cases (b.eval w).getLsbD i <;> rfl
    rw [rhs, or_eq_and_xor_xor] at h1
    exact h1.symm
  · intro h
    rw [h, ← or_eq_and_xor_xor]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases (a.eval w).getLsbD i <;> cases (b.eval w).getLsbD i <;> rfl

private theorem or_eq_zero_iff (a b : Word) : a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor <;> (
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have bi := congrArg (fun z => z.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at bi
      simp [bi.1, bi.2])
  · rintro ⟨rfl, rfl⟩; rfl

private theorem mux_zero {a b out : Word} (h : 0#64 &&& (a ^^^ b) = out ^^^ a) : out = a := by
  have : out ^^^ a = 0#64 := by simpa using h.symm
  exact eq_of_xor_zero this

private theorem mux_allOnes {a b out : Word} (h : (BitVec.allOnes 64) &&& (a ^^^ b) = out ^^^ a) :
    out = b := by
  rw [allOnes_and_word] at h
  have h1 := congrArg (· ^^^ a) h.symm
  have lhs : (out ^^^ a) ^^^ a = out := by simp [BitVec.xor_assoc]
  have rhs : (a ^^^ b) ^^^ a = b := by
    rw [BitVec.xor_comm a b, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [lhs, rhs] at h1
  exact h1

private theorem byte_bound_of_high_mask {x : Word} (h : x &&& 0xffffffffffffff00#64 = 0#64) :
    x.toNat < 256 := by
  have split : x = (x &&& 0xff#64) ||| (x &&& 0xffffffffffffff00#64) := by
    rw [← BitVec.and_or_distrib_left]
    have u : (0xff#64 : Word) ||| 0xffffffffffffff00#64 = BitVec.allOnes 64 := by decide
    rw [u, BitVec.and_allOnes]
  rw [h, BitVec.or_zero] at split
  rw [split, BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem high_mask_of_byte_bound {x : Word} (lt : x.toNat < 256) :
    x &&& 0xffffffffffffff00#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases ilt : i < 8
  · have m0 : (0xffffffffffffff00#64).getLsbD i = false := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [BitVec.getLsbD_and, m0]
  · have x0 : x.getLsbD i = false := by
      simp only [BitVec.getLsbD]
      have p8 : 256 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ i by omega)
        simpa using this
      have d0 : x.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, d0]
    simp [BitVec.getLsbD_and, x0]

/-- **Soundness**: every satisfying trace of `partialConservationRows` establishes `PartialConservation`. -/
theorem partialConservationRows_sound {w : Nat → Word}
    (h : ∀ r ∈ partialConservationRows, r.Sat w) : PartialConservation w := by
  simp only [partialConservationRows, List.forall_mem_append] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlive, ht22⟩, hchk⟩, hdel⟩, hnat⟩, hself⟩, hkey⟩, hmeta⟩, hauth⟩, hbal⟩
  -- 1. Liveness
  simp only [livenessRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, addRows_iff, WordAndRow.sat_eqLin_iff, wd,
    WordLin.eval_word, WordLin.eval_const] at hlive
  rcases hlive with ⟨⟨⟨⟨hone, hslpre⟩, hdlpre⟩, hslpost⟩, hdlpost⟩
  have unit : (w oneW).toNat = 1 := by rw [hone]; rfl
  -- 2. Mode bits and masks
  have bt22 := bitMaskRows_sound ht22
  have bchk := bitMaskRows_sound hchk
  have bdel := bitMaskRows_sound hdel
  have bnat := bitMaskRows_sound hnat
  have bself := bitMaskRows_sound hself
  -- 3. Self vs. distinct keys
  simp only [selfKeyRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, addRows_iff] at hkey
  rcases hkey with ⟨⟨hd01, hd23, hkdiff, hselfz, hnz, hsbaleq, hslampeq⟩, hnzpos⟩
  rw [orLinRow_iff] at hd01 hd23 hkdiff hnz
  rw [WordAndRow.sat_iff] at hselfz hsbaleq hslampeq
  simp only [wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const] at hd01 hd23 hkdiff hnz hselfz hsbaleq hslampeq
  have keyDiffZeroIff : w keyDiffW = 0#64 ↔ ∀ i, i < 4 → w (srcKeyW + i) = w (dstKeyW + i) := by
    rw [hkdiff, or_eq_zero_iff, hd01, hd23, or_eq_zero_iff, or_eq_zero_iff]
    constructor
    · rintro ⟨⟨e0, e1⟩, ⟨e2, e3⟩⟩ i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact eq_of_xor_zero e0
      · exact eq_of_xor_zero e1
      · exact eq_of_xor_zero e2
      · exact eq_of_xor_zero e3
    · intro hall
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [hall 0 (by decide), BitVec.xor_self]
      · rw [hall 1 (by decide), BitVec.xor_self]
      · rw [hall 2 (by decide), BitVec.xor_self]
      · rw [hall 3 (by decide), BitVec.xor_self]
  -- 4. Metadata
  simp only [metadataRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, Transfer.forall_range_map, WordAndRow.sat_eqLin_iff] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨hprog, hdprog⟩, ⟨hsplfee, hnatspl, hsstate, hdstate⟩⟩, hsmint⟩, hdmint⟩, ⟨hmdec, hcdec⟩⟩
  simp only [wd, WordLin.eval_word, WordLin.eval_const] at hdprog hsstate hdstate hsmint hdmint
  rw [WordAndRow.sat_iff] at hsplfee hnatspl hmdec hcdec
  simp only [notMask, wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const] at hsplfee hnatspl hmdec hcdec
  -- 5. Authority
  simp only [authorityRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, Transfer.forall_range_map, addRows_iff] at hauth
  rcases hauth with ⟨⟨⟨hauthmux, ⟨hdeltag, hdelreq, hdelspend⟩⟩, hdelrem⟩, hdelpost⟩
  rw [WordAndRow.sat_iff] at hdeltag hdelreq hdelspend
  simp only [wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const] at hdeltag hdelreq hdelspend
  -- 6. Balances and lamports
  simp only [balanceRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, addRows_iff] at hbal
  rcases hbal with ⟨⟨⟨⟨⟨⟨⟨⟨heffg, heffn, hefff, hlampd, hlampc⟩, hbalrem⟩, hfeesplit⟩, hdebit⟩, hcredit⟩, hwithheld⟩, hslamp⟩, hdlamp⟩
  rw [WordAndRow.sat_iff] at heffg heffn hefff hlampd hlampc
  simp only [notMask, wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const] at heffg heffn hefff hlampd hlampc
  have effG : (w effGrossW).toNat = effDelta (w isSelfW) (w grossAmtW) := by
    unfold effDelta
    rcases bself with ⟨sz, mz⟩ | ⟨so, mo⟩
    · rw [sz]; rw [mz] at heffg
      have : (0#64 ^^^ BitVec.allOnes 64) &&& w grossAmtW = w grossAmtW := allOnes_and_word _
      rw [← heffg, this]; rfl
    · rw [so]; rw [mo] at heffg
      have : (BitVec.allOnes 64 ^^^ BitVec.allOnes 64) &&& w grossAmtW = 0#64 := by simp
      rw [← heffg, this]; rfl
  have effN : (w effNetW).toNat = effDelta (w isSelfW) (w netAmtW) := by
    unfold effDelta
    rcases bself with ⟨sz, mz⟩ | ⟨so, mo⟩
    · rw [sz]; rw [mz] at heffn
      have : (0#64 ^^^ BitVec.allOnes 64) &&& w netAmtW = w netAmtW := allOnes_and_word _
      rw [← heffn, this]; rfl
    · rw [so]; rw [mo] at heffn
      have : (BitVec.allOnes 64 ^^^ BitVec.allOnes 64) &&& w netAmtW = 0#64 := by simp
      rw [← heffn, this]; rfl
  have effF : (w effFeeW).toNat = effDelta (w isSelfW) (w feeAmtW) := by
    unfold effDelta
    rcases bself with ⟨sz, mz⟩ | ⟨so, mo⟩
    · rw [sz]; rw [mz] at hefff
      have : (0#64 ^^^ BitVec.allOnes 64) &&& w feeAmtW = w feeAmtW := allOnes_and_word _
      rw [← hefff, this]; rfl
    · rw [so]; rw [mo] at hefff
      have : (BitVec.allOnes 64 ^^^ BitVec.allOnes 64) &&& w feeAmtW = 0#64 := by simp
      rw [← hefff, this]; rfl
  have selfPre : w isSelfW = 1#64 → w dstBalPreW = w srcBalPreW ∧ w dstLampPreW = w srcLampPreW := by
    intro so
    rcases bself with ⟨sz, _⟩ | ⟨_, mo⟩
    · rw [so] at sz; cases sz
    · rw [mo, allOnes_and_word] at hsbaleq hslampeq
      exact ⟨eq_of_xor_zero hsbaleq, eq_of_xor_zero hslampeq⟩
  have splZero : w isToken2022W = 0#64 → w feeAmtW = 0#64 := by
    intro bz
    rcases bt22 with ⟨_, mz⟩ | ⟨bo, _⟩
    · rw [mz] at hsplfee
      have : (0#64 ^^^ BitVec.allOnes 64) &&& w feeAmtW = w feeAmtW := allOnes_and_word _
      rw [this] at hsplfee
      exact hsplfee
    · rw [bz] at bo; cases bo
  have natSpl : w isNativeW = 1#64 → w isToken2022W = 0#64 := by
    intro no1
    rcases bnat with ⟨nz, _⟩ | ⟨_, mo⟩
    · rw [no1] at nz; cases nz
    · rw [mo, allOnes_and_word] at hnatspl
      exact hnatspl
  refine {
    srcPreLive := by omega
    dstPreLive := by omega
    srcPostLive := by omega
    dstPostLive := by omega
    token2022Bit := bt22.imp (·.1) (·.1)
    checkedBit := bchk.imp (·.1) (·.1)
    delegateBit := bdel.imp (·.1) (·.1)
    nativeBit := bnat.imp (·.1) (·.1)
    selfBit := bself.imp (·.1) (·.1)
    selfKeysEq := fun so => by
      rcases bself with ⟨sz, _⟩ | ⟨_, mo⟩
      · rw [so] at sz; cases sz
      · rw [mo, allOnes_and_word] at hselfz
        exact keyDiffZeroIff.1 hselfz
    distinctKeysNe := fun sz => by
      have kdNe : w keyDiffW ≠ 0#64 := by
        intro kz
        rw [kz, sz] at hnz
        have z0 : (w nzKeyW).toNat = 0 := by rw [hnz]; rfl
        omega
      if h0 : w (srcKeyW + 0) = w (dstKeyW + 0) then
        if h1 : w (srcKeyW + 1) = w (dstKeyW + 1) then
          if h2 : w (srcKeyW + 2) = w (dstKeyW + 2) then
            if h3 : w (srcKeyW + 3) = w (dstKeyW + 3) then
              exact False.elim (kdNe (keyDiffZeroIff.2 fun i hi => by
                rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
                · exact h0
                · exact h1
                · exact h2
                · exact h3))
            else exact ⟨3, by decide, h3⟩
          else exact ⟨2, by decide, h2⟩
        else exact ⟨1, by decide, h1⟩
      else exact ⟨0, by decide, h0⟩
    selfPreAgree := selfPre
    srcProgram := fun i hi => by
      have hi' := hprog i hi
      rw [WordAndRow.sat_iff] at hi'
      simp only [wd, WordLin.eval_word, WordLin.eval_const, WordLin.eval_xor] at hi'
      rcases bt22 with ⟨bz, mz⟩ | ⟨bo, mo⟩
      · rw [bz, ite_eq_right zero_ne_one]
        rw [mz] at hi'
        exact mux_zero hi'
      · rw [bo, ite_eq_left rfl]
        rw [mo] at hi'
        exact mux_allOnes hi'
    dstProgram := hdprog
    splZeroFee := splZero
    nativeIsSpl := natSpl
    srcInitialized := hsstate
    dstInitialized := hdstate
    srcMint := hsmint
    dstMint := hdmint
    mintDecimalsByte := byte_bound_of_high_mask hmdec
    checkedDecimals := fun co => by
      rcases bchk with ⟨cz, _⟩ | ⟨_, mo⟩
      · rw [co] at cz; cases cz
      · rw [mo, allOnes_and_word] at hcdec
        exact eq_of_xor_zero hcdec
    ownerAuth := fun dz i hi => by
      have ha := hauthmux i hi
      rw [WordAndRow.sat_iff] at ha
      simp only [wd, WordLin.eval_word, WordLin.eval_xor] at ha
      rcases bdel with ⟨_, mz⟩ | ⟨do1, _⟩
      · rw [mz] at ha; exact mux_zero ha
      · rw [dz] at do1; cases do1
    delegateAuth := fun do1 => by
      rcases bdel with ⟨dz, _⟩ | ⟨_, mo⟩
      · rw [do1] at dz; cases dz
      · rw [mo, allOnes_and_word] at hdeltag hdelreq hdelspend
        refine ⟨eq_of_xor_zero hdeltag, fun i hi => ?_, ?_, ?_⟩
        · have ha := hauthmux i hi
          rw [WordAndRow.sat_iff] at ha
          simp only [wd, WordLin.eval_word, WordLin.eval_xor, mo] at ha
          exact mux_allOnes ha
        · rw [← hdelreq] at hdelrem; omega
        · rw [← hdelspend, effG] at hdelpost; omega
    ownerDelFrame := fun dz => by
      rcases bdel with ⟨_, mz⟩ | ⟨do1, _⟩
      · rw [mz, BitVec.zero_and] at hdelspend
        apply BitVec.eq_of_toNat_eq
        have z0 : (w delSpendW).toNat = 0 := by rw [← hdelspend]; rfl
        omega
      · rw [dz] at do1; cases do1
    sufficientFunds := by omega
    feeSplit := by omega
    debit := by rw [← effG]; omega
    credit := by rw [← effN]; omega
    withheldCredit := by rw [← effF]; omega
    nonNativeLamports := fun nz => by
      rcases bnat with ⟨_, mz⟩ | ⟨no1, _⟩
      · rw [mz, BitVec.zero_and] at hlampd hlampc
        have zd : (w lampDebitW).toNat = 0 := by rw [← hlampd]; rfl
        have zc : (w lampCreditW).toNat = 0 := by rw [← hlampc]; rfl
        exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩
      · rw [nz] at no1; cases no1
    nativeLamports := fun no1 => by
      rcases bnat with ⟨nz, _⟩ | ⟨_, mo⟩
      · rw [no1] at nz; cases nz
      · rw [mo, allOnes_and_word] at hlampd hlampc
        rw [← hlampd, effG] at hslamp
        rw [← hlampc, effN] at hdlamp
        exact ⟨by omega, by omega⟩
    totalConserved := by
      unfold stepEndpointSupplyPre stepEndpointSupplyPost
      rcases bself with ⟨sz, _⟩ | ⟨so, _⟩
      · rw [sz, ite_eq_right zero_ne_one, ite_eq_right zero_ne_one]
        unfold effDelta at effG effN effF
        rw [sz, ite_eq_right zero_ne_one] at effG effN effF
        omega
      · have hv := selfPre so
        have hb : (w dstBalPreW).toNat = (w srcBalPreW).toNat := by rw [hv.1]
        rw [so, ite_eq_left rfl, ite_eq_left rfl]
        unfold effDelta at effG effN effF
        rw [so, ite_eq_left rfl] at effG effN effF
        omega
    lamportsConserved := by
      unfold stepEndpointLamportsPre stepEndpointLamportsPost
      rcases bnat with ⟨nz, mz⟩ | ⟨no1, mo⟩
      · rw [mz, BitVec.zero_and] at hlampd hlampc
        have zd : (w lampDebitW).toNat = 0 := by rw [← hlampd]; rfl
        have zc : (w lampCreditW).toNat = 0 := by rw [← hlampc]; rfl
        rcases bself with ⟨sz, _⟩ | ⟨so, _⟩
        · rw [sz, ite_eq_right zero_ne_one, ite_eq_right zero_ne_one]; omega
        · rw [so, ite_eq_left rfl, ite_eq_left rfl]; omega
      · have fz : (w feeAmtW).toNat = 0 := by rw [splZero (natSpl no1)]; rfl
        rw [mo, allOnes_and_word] at hlampd hlampc
        rw [← hlampd] at hslamp
        rw [← hlampc] at hdlamp
        rcases bself with ⟨sz, _⟩ | ⟨so, _⟩
        · rw [sz, ite_eq_right zero_ne_one, ite_eq_right zero_ne_one]
          unfold effDelta at effG effN
          rw [sz, ite_eq_right zero_ne_one] at effG effN
          omega
        · rw [so, ite_eq_left rfl, ite_eq_left rfl]
          unfold effDelta at effG effN
          rw [so, ite_eq_left rfl] at effG effN
          omega
  }

#assert_std_axioms partialConservationRows_sound

/-- Deterministic witness solver producing all 94 words from the 65 given / port words `g`. -/
def solveTrace (g : Nat → Word) (i : Nat) : Word :=
  if i < 65 then g i
  else match i with
  | 65 => 1#64
  | 66 => g 28 - 1#64
  | 67 => g 40 - 1#64
  | 68 => g 63 - 1#64
  | 69 => g 64 - 1#64
  | 70 => g 48 <<< 63
  | 71 => (g 48 <<< 63).sshiftRight 63
  | 72 => g 47 <<< 63
  | 73 => (g 47 <<< 63).sshiftRight 63
  | 74 => g 49 <<< 63
  | 75 => (g 49 <<< 63).sshiftRight 63
  | 76 => g 50 <<< 63
  | 77 => (g 50 <<< 63).sshiftRight 63
  | 78 => g 51 <<< 63
  | 79 => (g 51 <<< 63).sshiftRight 63
  | 80 => (g 0 ^^^ g 4) ||| (g 1 ^^^ g 5)
  | 81 => (g 2 ^^^ g 6) ||| (g 3 ^^^ g 7)
  | 82 => ((g 0 ^^^ g 4) ||| (g 1 ^^^ g 5)) ||| ((g 2 ^^^ g 6) ||| (g 3 ^^^ g 7))
  | 83 => (((g 0 ^^^ g 4) ||| (g 1 ^^^ g 5)) ||| ((g 2 ^^^ g 6) ||| (g 3 ^^^ g 7))) ||| g 51
  | 84 => ((((g 0 ^^^ g 4) ||| (g 1 ^^^ g 5)) ||| ((g 2 ^^^ g 6) ||| (g 3 ^^^ g 7))) ||| g 51) - 1#64
  | 85 => (((g 51 <<< 63).sshiftRight 63) ^^^ BitVec.allOnes 64) &&& g 56
  | 86 => (((g 51 <<< 63).sshiftRight 63) ^^^ BitVec.allOnes 64) &&& g 57
  | 87 => (((g 51 <<< 63).sshiftRight 63) ^^^ BitVec.allOnes 64) &&& g 58
  | 88 => BitVec.ofNat 64 ((g 16).toNat - (g 56).toNat)
  | 89 => ((g 49 <<< 63).sshiftRight 63) &&& g 56
  | 90 => BitVec.ofNat 64 ((g 23).toNat - (((g 49 <<< 63).sshiftRight 63) &&& g 56).toNat)
  | 91 => ((g 49 <<< 63).sshiftRight 63) &&& ((((g 51 <<< 63).sshiftRight 63) ^^^ BitVec.allOnes 64) &&& g 56)
  | 92 => ((g 50 <<< 63).sshiftRight 63) &&& ((((g 51 <<< 63).sshiftRight 63) ^^^ BitVec.allOnes 64) &&& g 56)
  | 93 => ((g 50 <<< 63).sshiftRight 63) &&& ((((g 51 <<< 63).sshiftRight 63) ^^^ BitVec.allOnes 64) &&& g 57)
  | _  => 0#64

private theorem solveTrace_lt {g : Nat → Word} {i : Nat} (hi : i < 65) : solveTrace g i = g i := by
  unfold solveTrace; simp [hi]

private theorem sub_toNat_add {a b : Nat} (hle : b ≤ a) (hlt : a < 2 ^ 64) :
    (BitVec.ofNat 64 (a - b)).toNat + b = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Completeness**: every valid `PartialConservation` trace satisfies `partialConservationRows`. -/
theorem partialConservationRows_complete {g : Nat → Word} (pc : PartialConservation g) :
    ∀ r ∈ partialConservationRows, r.Sat (solveTrace g) := by
  let w := solveTrace g
  have gw : ∀ i, i < 65 → w i = g i := fun i hi => solveTrace_lt hi
  simp only [partialConservationRows, List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- 1. livenessRows
    simp only [livenessRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, addRows_iff, WordAndRow.sat_eqLin_iff, wd,
      WordLin.eval_word, WordLin.eval_const]
    have w65 : w 65 = 1#64 := rfl
    have w66 : w 66 = g 28 - 1#64 := rfl
    have w67 : w 67 = g 40 - 1#64 := rfl
    have w68 : w 68 = g 63 - 1#64 := rfl
    have w69 : w 69 = g 64 - 1#64 := rfl
    refine ⟨⟨⟨⟨w65, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · change (w 28).toNat = (w 66).toNat + (w 65).toNat
      rw [gw 28 (by decide), w66, w65]; exact Transfer.sub_one_toNat pc.srcPreLive
    · change (w 40).toNat = (w 67).toNat + (w 65).toNat
      rw [gw 40 (by decide), w67, w65]; exact Transfer.sub_one_toNat pc.dstPreLive
    · change (w 63).toNat = (w 68).toNat + (w 65).toNat
      rw [gw 63 (by decide), w68, w65]; exact Transfer.sub_one_toNat pc.srcPostLive
    · change (w 64).toNat = (w 69).toNat + (w 65).toNat
      rw [gw 64 (by decide), w69, w65]; exact Transfer.sub_one_toNat pc.dstPostLive
  · -- 2. isToken2022 bitMask
    have h48 : solveTrace g 48 = g 48 := solveTrace_lt (by decide)
    exact bitMaskRows_complete (by rw [h48]; exact pc.token2022Bit)
      (by rw [h48]; rfl) rfl
  · -- 3. isChecked bitMask
    have h47 : solveTrace g 47 = g 47 := solveTrace_lt (by decide)
    exact bitMaskRows_complete (by rw [h47]; exact pc.checkedBit)
      (by rw [h47]; rfl) rfl
  · -- 4. useDelegate bitMask
    have h49 : solveTrace g 49 = g 49 := solveTrace_lt (by decide)
    exact bitMaskRows_complete (by rw [h49]; exact pc.delegateBit)
      (by rw [h49]; rfl) rfl
  · -- 5. isNative bitMask
    have h50 : solveTrace g 50 = g 50 := solveTrace_lt (by decide)
    exact bitMaskRows_complete (by rw [h50]; exact pc.nativeBit)
      (by rw [h50]; rfl) rfl
  · -- 6. isSelf bitMask
    have h51 : solveTrace g 51 = g 51 := solveTrace_lt (by decide)
    exact bitMaskRows_complete (by rw [h51]; exact pc.selfBit)
      (by rw [h51]; rfl) rfl
  · -- 7. selfKeyRows
    simp only [selfKeyRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, addRows_iff]
    have g0 := gw 0 (by decide); have g1 := gw 1 (by decide)
    have g2 := gw 2 (by decide); have g3 := gw 3 (by decide)
    have g4 := gw 4 (by decide); have g5 := gw 5 (by decide)
    have g6 := gw 6 (by decide); have g7 := gw 7 (by decide)
    have g16 := gw 16 (by decide); have g28 := gw 28 (by decide)
    have g33 := gw 33 (by decide); have g40 := gw 40 (by decide)
    have g51 := gw 51 (by decide)
    have w65 : w 65 = 1#64 := rfl
    have w79 : w 79 = (g 51 <<< 63).sshiftRight 63 := rfl
    have w80 : w 80 = (g 0 ^^^ g 4) ||| (g 1 ^^^ g 5) := rfl
    have w81 : w 81 = (g 2 ^^^ g 6) ||| (g 3 ^^^ g 7) := rfl
    have w82 : w 82 = w 80 ||| w 81 := rfl
    have w83 : w 83 = w 82 ||| g 51 := rfl
    have w84 : w 84 = w 83 - 1#64 := rfl
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [orLinRow_iff]; simp only [wd, WordLin.eval_xor, WordLin.eval_word]
      change w 80 = (w 0 ^^^ w 4) ||| (w 1 ^^^ w 5); rw [g0, g1, g4, g5]; exact w80
    · rw [orLinRow_iff]; simp only [wd, WordLin.eval_xor, WordLin.eval_word]
      change w 81 = (w 2 ^^^ w 6) ||| (w 3 ^^^ w 7); rw [g2, g3, g6, g7]; exact w81
    · rw [orLinRow_iff]; simp only [wd, WordLin.eval_word]; exact w82
    · rw [WordAndRow.sat_iff]; simp only [wd, WordLin.eval_word, WordLin.eval_const]
      change w 79 &&& w 82 = 0#64
      rw [w79]
      rcases pc.selfBit with sz | so
      · rw [sz, mask_zero, BitVec.zero_and]
      · have heq := pc.selfKeysEq so
        have e0 : g 0 = g 4 := heq 0 (by decide)
        have e1 : g 1 = g 5 := heq 1 (by decide)
        have e2 : g 2 = g 6 := heq 2 (by decide)
        have e3 : g 3 = g 7 := heq 3 (by decide)
        have z80 : w 80 = 0#64 := by simp [w80, e0, e1]
        have z81 : w 81 = 0#64 := by simp [w81, e2, e3]
        rw [w82, z80, z81, BitVec.or_self, BitVec.and_zero]
    · rw [orLinRow_iff]; simp only [wd, WordLin.eval_word]
      change w 83 = w 82 ||| w 51; rw [g51]; exact w83
    · rw [WordAndRow.sat_iff]; simp only [wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const]
      change w 79 &&& (w 33 ^^^ w 16) = 0#64
      rw [w79, g33, g16]
      rcases pc.selfBit with sz | so
      · rw [sz, mask_zero, BitVec.zero_and]
      · rw [(pc.selfPreAgree so).1, BitVec.xor_self, BitVec.and_zero]
    · rw [WordAndRow.sat_iff]; simp only [wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const]
      change w 79 &&& (w 40 ^^^ w 28) = 0#64
      rw [w79, g40, g28]
      rcases pc.selfBit with sz | so
      · rw [sz, mask_zero, BitVec.zero_and]
      · rw [(pc.selfPreAgree so).2, BitVec.xor_self, BitVec.and_zero]
    · change (w 83).toNat = (w 84).toNat + (w 65).toNat
      rw [w84, w65]
      have nzPos : 1 ≤ (w 83).toNat := by
        rcases pc.selfBit with sz | so
        · obtain ⟨i, hi, hne⟩ := pc.distinctKeysNe sz
          have kNe : w 82 ≠ 0#64 := by
            intro kz
            rw [w82, or_eq_zero_iff, w80, w81, or_eq_zero_iff, or_eq_zero_iff] at kz
            rcases kz with ⟨⟨e0, e1⟩, ⟨e2, e3⟩⟩
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
            · exact hne (eq_of_xor_zero e0)
            · exact hne (eq_of_xor_zero e1)
            · exact hne (eq_of_xor_zero e2)
            · exact hne (eq_of_xor_zero e3)
          rw [w83, sz, BitVec.or_zero]
          have : (w 82).toNat ≠ 0 := fun tz => kNe (BitVec.eq_of_toNat_eq tz)
          omega
        · rw [w83, so]
          have b0 : (w 82 ||| 1#64).getLsbD 0 = true := by simp
          have nz : w 82 ||| 1#64 ≠ 0#64 := fun z => by rw [z] at b0; cases b0
          have : (w 82 ||| 1#64).toNat ≠ 0 := fun tz => nz (BitVec.eq_of_toNat_eq tz)
          omega
      exact Transfer.sub_one_toNat nzPos
  · -- 8. metadataRows
    simp only [metadataRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, Transfer.forall_range_map, WordAndRow.sat_eqLin_iff]
    have w71 : w 71 = (g 48 <<< 63).sshiftRight 63 := rfl
    have w73 : w 73 = (g 47 <<< 63).sshiftRight 63 := rfl
    have w77 : w 77 = (g 50 <<< 63).sshiftRight 63 := rfl
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩
    · intro i hi
      rw [WordAndRow.sat_iff]
      simp only [wd, WordLin.eval_word, WordLin.eval_const, WordLin.eval_xor]
      change w 71 &&& (splProgramWord i ^^^ token2022Word i) = w (24 + i) ^^^ splProgramWord i
      rw [w71, gw (24 + i) (by omega)]
      have hp := pc.srcProgram i hi
      rcases pc.token2022Bit with bz | bo
      · rw [bz, ite_eq_right zero_ne_one] at hp
        rw [bz, mask_zero, BitVec.zero_and, hp, BitVec.xor_self]
      · rw [bo, ite_eq_left rfl] at hp
        rw [bo, mask_one, allOnes_and_word, hp, BitVec.xor_comm]
    · intro i hi
      simp only [wd, WordLin.eval_word]
      change w (36 + i) = w (24 + i)
      rw [gw (36 + i) (by omega), gw (24 + i) (by omega)]
      exact pc.dstProgram i hi
    · rw [WordAndRow.sat_iff]
      simp only [notMask, wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const]
      change (w 71 ^^^ BitVec.allOnes 64) &&& w 58 = 0#64
      rw [w71, gw 58 (by decide)]
      rcases pc.token2022Bit with bz | bo
      · rw [pc.splZeroFee bz, BitVec.and_zero]
      · rw [bo, mask_one, BitVec.xor_self, BitVec.zero_and]
    · rw [WordAndRow.sat_iff]
      simp only [wd, WordLin.eval_word, WordLin.eval_const]
      change w 77 &&& w 48 = 0#64
      rw [w77, gw 48 (by decide)]
      rcases pc.nativeBit with nz | no1
      · rw [nz, mask_zero, BitVec.zero_and]
      · rw [pc.nativeIsSpl no1, BitVec.and_zero]
    · simp only [wd, WordLin.eval_word, WordLin.eval_const]
      change w 22 = 1#64; rw [gw 22 (by decide)]; exact pc.srcInitialized
    · simp only [wd, WordLin.eval_word, WordLin.eval_const]
      change w 34 = 1#64; rw [gw 34 (by decide)]; exact pc.dstInitialized
    · intro i hi
      simp only [wd, WordLin.eval_word]
      change w (8 + i) = w (41 + i)
      rw [gw (8 + i) (by omega), gw (41 + i) (by omega)]; exact pc.srcMint i hi
    · intro i hi
      simp only [wd, WordLin.eval_word]
      change w (29 + i) = w (41 + i)
      rw [gw (29 + i) (by omega), gw (41 + i) (by omega)]; exact pc.dstMint i hi
    · rw [WordAndRow.sat_iff]
      simp only [wd, WordLin.eval_word, WordLin.eval_const]
      change w 45 &&& 0xffffffffffffff00#64 = 0#64
      rw [gw 45 (by decide)]; exact high_mask_of_byte_bound pc.mintDecimalsByte
    · rw [WordAndRow.sat_iff]
      simp only [wd, WordLin.eval_word, WordLin.eval_xor, WordLin.eval_const]
      change w 73 &&& (w 46 ^^^ w 45) = 0#64
      rw [w73, gw 46 (by decide), gw 45 (by decide)]
      rcases pc.checkedBit with cz | co
      · rw [cz, mask_zero, BitVec.zero_and]
      · rw [co, pc.checkedDecimals co, BitVec.xor_self, BitVec.and_zero]
  · -- 9. authorityRows
    simp only [authorityRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, Transfer.forall_range_map, addRows_iff]
    have w75 : w 75 = (g 49 <<< 63).sshiftRight 63 := rfl
    have w79 : w 79 = (g 51 <<< 63).sshiftRight 63 := rfl
    have w85 : w 85 = (w 79 ^^^ BitVec.allOnes 64) &&& g 56 := rfl
    have w89 : w 89 = w 75 &&& g 56 := rfl
    have w90 : w 90 = BitVec.ofNat 64 ((g 23).toNat - (w 89).toNat) := rfl
    have w91 : w 91 = w 75 &&& w 85 := rfl
    refine ⟨⟨⟨?_, ⟨?_, ?_, ?_⟩⟩, ?_⟩, ?_⟩
    · intro i hi
      rw [WordAndRow.sat_iff]
      simp only [wd, WordLin.eval_word, WordLin.eval_xor]
      change w 75 &&& (w (12 + i) ^^^ w (18 + i)) = w (52 + i) ^^^ w (12 + i)
      rw [w75, gw (12 + i) (by omega), gw (18 + i) (by omega), gw (52 + i) (by omega)]
      rcases pc.delegateBit with dz | do1
      · rw [dz, mask_zero, BitVec.zero_and, pc.ownerAuth dz i hi, BitVec.xor_self]
      · rw [do1, mask_one, allOnes_and_word, (pc.delegateAuth do1).2.1 i hi, BitVec.xor_comm]
    · rw [WordAndRow.sat_iff]
      simp only [wd, WordLin.eval_word, WordLin.eval_xor, WordLin.eval_const]
      change w 75 &&& (w 17 ^^^ 1#64) = 0#64
      rw [w75, gw 17 (by decide)]
      rcases pc.delegateBit with dz | do1
      · rw [dz, mask_zero, BitVec.zero_and]
      · rw [do1, (pc.delegateAuth do1).1, BitVec.xor_self, BitVec.and_zero]
    · rw [WordAndRow.sat_iff]
      simp only [wd, WordLin.eval_word]
      change w 75 &&& w 56 = w 89
      rw [gw 56 (by decide), w89]
    · rw [WordAndRow.sat_iff]
      simp only [wd, WordLin.eval_word]
      change w 75 &&& w 85 = w 91
      rw [w91]
    · change (w 23).toNat = (w 90).toNat + (w 89).toNat
      rw [gw 23 (by decide), w90]
      have hle : (w 89).toNat ≤ (g 23).toNat := by
        rw [w89, w75]
        rcases pc.delegateBit with dz | do1
        · rw [dz, mask_zero, BitVec.zero_and]; simp
        · rw [do1, mask_one, allOnes_and_word]; exact (pc.delegateAuth do1).2.2.1
      exact (sub_toNat_add hle (g 23).isLt).symm
    · change (w 23).toNat = (w 60).toNat + (w 91).toNat
      rw [gw 23 (by decide), gw 60 (by decide), w91, w75]
      rcases pc.delegateBit with dz | do1
      · rw [dz, mask_zero, BitVec.zero_and, pc.ownerDelFrame dz]; simp
      · rw [do1, mask_one, allOnes_and_word]
        have effG : (w 85).toNat = effDelta (g 51) (g 56) := by
          rw [w85, w79]; unfold effDelta
          rcases pc.selfBit with sz | so
          · rw [sz, ite_eq_right zero_ne_one, mask_zero]
            have : (0#64 ^^^ BitVec.allOnes 64) &&& g 56 = g 56 := allOnes_and_word _
            rw [this]
          · rw [so, ite_eq_left rfl, mask_one, BitVec.xor_self, BitVec.zero_and]; rfl
        rw [effG]
        exact (pc.delegateAuth do1).2.2.2.symm
  · -- 10. balanceRows
    simp only [balanceRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, addRows_iff]
    have w77 : w 77 = (g 50 <<< 63).sshiftRight 63 := rfl
    have w79 : w 79 = (g 51 <<< 63).sshiftRight 63 := rfl
    have w85 : w 85 = (w 79 ^^^ BitVec.allOnes 64) &&& g 56 := rfl
    have w86 : w 86 = (w 79 ^^^ BitVec.allOnes 64) &&& g 57 := rfl
    have w87 : w 87 = (w 79 ^^^ BitVec.allOnes 64) &&& g 58 := rfl
    have w88 : w 88 = BitVec.ofNat 64 ((g 16).toNat - (g 56).toNat) := rfl
    have w92 : w 92 = w 77 &&& w 85 := rfl
    have w93 : w 93 = w 77 &&& w 86 := rfl
    have effG : (w 85).toNat = effDelta (g 51) (g 56) := by
      rw [w85, w79]; unfold effDelta
      rcases pc.selfBit with sz | so
      · rw [sz, ite_eq_right zero_ne_one, mask_zero]
        have : (0#64 ^^^ BitVec.allOnes 64) &&& g 56 = g 56 := allOnes_and_word _
        rw [this]
      · rw [so, ite_eq_left rfl, mask_one, BitVec.xor_self, BitVec.zero_and]; rfl
    have effN : (w 86).toNat = effDelta (g 51) (g 57) := by
      rw [w86, w79]; unfold effDelta
      rcases pc.selfBit with sz | so
      · rw [sz, ite_eq_right zero_ne_one, mask_zero]
        have : (0#64 ^^^ BitVec.allOnes 64) &&& g 57 = g 57 := allOnes_and_word _
        rw [this]
      · rw [so, ite_eq_left rfl, mask_one, BitVec.xor_self, BitVec.zero_and]; rfl
    have effF : (w 87).toNat = effDelta (g 51) (g 58) := by
      rw [w87, w79]; unfold effDelta
      rcases pc.selfBit with sz | so
      · rw [sz, ite_eq_right zero_ne_one, mask_zero]
        have : (0#64 ^^^ BitVec.allOnes 64) &&& g 58 = g 58 := allOnes_and_word _
        rw [this]
      · rw [so, ite_eq_left rfl, mask_one, BitVec.xor_self, BitVec.zero_and]; rfl
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [WordAndRow.sat_iff]; simp only [notMask, wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const]
      change (w 79 ^^^ BitVec.allOnes 64) &&& w 56 = w 85; rw [gw 56 (by decide), w85]
    · rw [WordAndRow.sat_iff]; simp only [notMask, wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const]
      change (w 79 ^^^ BitVec.allOnes 64) &&& w 57 = w 86; rw [gw 57 (by decide), w86]
    · rw [WordAndRow.sat_iff]; simp only [notMask, wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const]
      change (w 79 ^^^ BitVec.allOnes 64) &&& w 58 = w 87; rw [gw 58 (by decide), w87]
    · rw [WordAndRow.sat_iff]; simp only [wd, WordLin.eval_word]
      change w 77 &&& w 85 = w 92; rw [w92]
    · rw [WordAndRow.sat_iff]; simp only [wd, WordLin.eval_word]
      change w 77 &&& w 86 = w 93; rw [w93]
    · change (w 16).toNat = (w 88).toNat + (w 56).toNat
      rw [gw 16 (by decide), gw 56 (by decide), w88]
      exact (sub_toNat_add pc.sufficientFunds (g 16).isLt).symm
    · change (w 56).toNat = (w 57).toNat + (w 58).toNat
      rw [gw 56 (by decide), gw 57 (by decide), gw 58 (by decide)]; exact pc.feeSplit.symm
    · change (w 16).toNat = (w 59).toNat + (w 85).toNat
      rw [gw 16 (by decide), gw 59 (by decide), effG]; exact pc.debit.symm
    · change (w 61).toNat = (w 33).toNat + (w 86).toNat
      rw [gw 61 (by decide), gw 33 (by decide), effN]; exact pc.credit.symm
    · change (w 62).toNat = (w 35).toNat + (w 87).toNat
      rw [gw 62 (by decide), gw 35 (by decide), effF]; exact pc.withheldCredit.symm
    · change (w 28).toNat = (w 63).toNat + (w 92).toNat
      rw [gw 28 (by decide), gw 63 (by decide), w92, w77]
      rcases pc.nativeBit with nz | no1
      · rw [nz, mask_zero, BitVec.zero_and, (pc.nonNativeLamports nz).1]; simp
      · rw [no1, mask_one, allOnes_and_word, effG]; exact (pc.nativeLamports no1).1.symm
    · change (w 64).toNat = (w 40).toNat + (w 93).toNat
      rw [gw 64 (by decide), gw 40 (by decide), w93, w77]
      rcases pc.nativeBit with nz | no1
      · rw [nz, mask_zero, BitVec.zero_and, (pc.nonNativeLamports nz).2]; simp
      · rw [no1, mask_one, allOnes_and_word, effN]; exact (pc.nativeLamports no1).2.symm

#assert_std_axioms partialConservationRows_complete

/-- A trace the rows hold of: the Token-2022 transfer of 536,489,440 units with 5,364,895 withheld
that `panzk-zkvm`'s tests prove, so `PartialConservation` is not empty. -/
def feeTransfer (i : Nat) : Word :=
  if i < 4 then 1#64 else if i < 8 then 2#64
  else if i < 12 then 9#64 else if i < 16 then 7#64
  else if 24 ≤ i ∧ i < 28 then token2022Word (i - 24)
  else if 29 ≤ i ∧ i < 33 then 9#64
  else if 36 ≤ i ∧ i < 40 then token2022Word (i - 36)
  else if 41 ≤ i ∧ i < 45 then 9#64
  else if 52 ≤ i ∧ i < 56 then 7#64
  else match i with
  | 16 => 4892238600#64 | 22 => 1#64 | 28 => 2039280#64
  | 33 => 30579640408#64 | 34 => 1#64 | 40 => 2039280#64
  | 45 => 6#64 | 46 => 6#64 | 47 => 1#64 | 48 => 1#64
  | 56 => 536489440#64 | 57 => 531124545#64 | 58 => 5364895#64
  | 59 => 4355749160#64 | 61 => 31110764953#64 | 62 => 5364895#64
  | 63 => 2039280#64 | 64 => 2039280#64
  | _ => 0#64

theorem feeTransfer_conserves : PartialConservation feeTransfer := by
  constructor <;> decide

#assert_std_axioms feeTransfer_conserves

/-! ## A slot's steps in a row

The receiver keeps, for every opened account, its state from the image before the slot, checks each
step's pre words against it and moves it to the step's post words. `Runs` is that walk, and
`runs_conserve` what it conserves from the first state to the last. -/

/-- An account's address, four words. -/
abbrev Key := List Word

/-- What the steps move in an account. -/
structure Acct where
  balance : Nat
  withheld : Nat
  lamports : Nat

def srcKeyOf (w : Nat → Word) : Key := (List.range 4).map fun i => w (srcKeyW + i)
def dstKeyOf (w : Nat → Word) : Key := (List.range 4).map fun i => w (dstKeyW + i)

/-- The step's pre words are the accounts' state. -/
structure Reads (σ : Key → Acct) (w : Nat → Word) : Prop where
  srcBalance : (w srcBalPreW).toNat = (σ (srcKeyOf w)).balance
  srcLamports : (w srcLampPreW).toNat = (σ (srcKeyOf w)).lamports
  dstBalance : (w dstBalPreW).toNat = (σ (dstKeyOf w)).balance
  dstWithheld : (w dstWithheldPreW).toNat = (σ (dstKeyOf w)).withheld
  dstLamports : (w dstLampPreW).toNat = (σ (dstKeyOf w)).lamports

/-- The accounts after the step: the source and the destination at the post words, the source's
withheld fee and every other account as they were. -/
def after (σ : Key → Acct) (w : Nat → Word) (k : Key) : Acct :=
  if k = srcKeyOf w then
    ⟨(w srcBalPostW).toNat,
     if srcKeyOf w = dstKeyOf w then (w dstWithheldPostW).toNat else (σ k).withheld,
     (w srcLampPostW).toNat⟩
  else if k = dstKeyOf w then ⟨(w dstBalPostW).toNat, (w dstWithheldPostW).toNat, (w dstLampPostW).toNat⟩
  else σ k

/-- The steps `ws` lead the accounts from `σ` to `σ'`, each satisfying the rows. -/
def Runs : (Key → Acct) → List (Nat → Word) → (Key → Acct) → Prop
  | σ, [], σ' => σ' = σ
  | σ, w :: ws, σ' => Reads σ w ∧ (∀ r ∈ partialConservationRows, r.Sat w) ∧ Runs (after σ w) ws σ'

private theorem sum_one {f g : Key → Nat} {s : Key} : ∀ {K : List Key}, K.Nodup → s ∈ K →
    (∀ k, k ≠ s → g k = f k) → (K.map g).sum + f s = (K.map f).sum + g s
  | [], _, hs, _ => absurd hs List.not_mem_nil
  | k :: K, nd, hs, off => by
    have ⟨hk, nd'⟩ := List.nodup_cons.1 nd
    simp only [List.map_cons, List.sum_cons]
    if e : k = s then
      subst e
      have same : K.map g = K.map f := List.map_congr_left fun x hx => off x fun h => hk (h ▸ hx)
      rw [same]; omega
    else
      have hs' : s ∈ K := (List.mem_cons.1 hs).resolve_left fun h => e h.symm
      have ih := sum_one nd' hs' off
      rw [off k e]; omega

private theorem sum_two {f g : Key → Nat} {s d : Key} {K : List Key} (nd : K.Nodup) (hs : s ∈ K)
    (hd : d ∈ K) (ne : s ≠ d) (off : ∀ k, k ≠ s → k ≠ d → g k = f k) :
    (K.map g).sum + f s + f d = (K.map f).sum + g s + g d := by
  let m : Key → Nat := fun k => if k = s then g s else f k
  have a : (K.map m).sum + f s = (K.map f).sum + m s := sum_one nd hs fun k h => by simp [m, h]
  have b : (K.map g).sum + m d = (K.map m).sum + g d := sum_one nd hd fun k h => by
    if e : k = s then simp [m, e] else simp [m, e, off k e h]
  have ms : m s = g s := by simp [m]
  have md : m d = f d := by simp [m, Ne.symm ne]
  omega

private theorem keys_eq_iff (w : Nat → Word) :
    srcKeyOf w = dstKeyOf w ↔ ∀ i, i < 4 → w (srcKeyW + i) = w (dstKeyW + i) := by
  simp [srcKeyOf, dstKeyOf, List.map_inj_left]

/-- The tokens held and withheld over the accounts `K`, and their lamports. -/
def tokens (K : List Key) (σ : Key → Acct) : Nat := (K.map fun k => (σ k).balance + (σ k).withheld).sum
def lamports (K : List Key) (σ : Key → Acct) : Nat := (K.map fun k => (σ k).lamports).sum

private theorem step_conserves {σ : Key → Acct} {w : Nat → Word} (rd : Reads σ w)
    (h : ∀ r ∈ partialConservationRows, r.Sat w) {K : List Key} (nd : K.Nodup)
    (both : srcKeyOf w ∈ K ↔ dstKeyOf w ∈ K) :
    tokens K (after σ w) = tokens K σ ∧ lamports K (after σ w) = lamports K σ := by
  have pc := partialConservationRows_sound h
  have tok := pc.totalConserved
  have lam := pc.lamportsConserved
  unfold stepEndpointSupplyPre stepEndpointSupplyPost at tok
  unfold stepEndpointLamportsPre stepEndpointLamportsPost at lam
  have ⟨r1, r2, r3, r4, r5⟩ := rd
  if hs : srcKeyOf w ∈ K then
    have hd := both.1 hs
    if e : srcKeyOf w = dstKeyOf w then
      have one : w isSelfW = 1#64 := pc.selfBit.resolve_left fun z =>
        let ⟨i, hi, ne⟩ := pc.distinctKeysNe z
        ne ((keys_eq_iff w).1 e i hi)
      rw [ite_eq_left one, ite_eq_left one] at tok lam
      have off : ∀ k, k ≠ srcKeyOf w → after σ w k = σ k := fun k h1 => by
        simp [after, h1, show k ≠ dstKeyOf w from e ▸ h1]
      have at_s : after σ w (srcKeyOf w) =
          ⟨(w srcBalPostW).toNat, (w dstWithheldPostW).toNat, (w srcLampPostW).toNat⟩ := by simp [after, e]
      have t := sum_one (f := fun k => (σ k).balance + (σ k).withheld)
        (g := fun k => (after σ w k).balance + (after σ w k).withheld) nd hs fun k h1 => by simp only [off k h1]
      have l := sum_one (f := fun k => (σ k).lamports) (g := fun k => (after σ w k).lamports) nd hs
        fun k h1 => by simp only [off k h1]
      simp only [at_s] at t l
      rw [← e] at r4
      unfold tokens lamports
      constructor <;> omega
    else
      have zero : w isSelfW = 0#64 := pc.selfBit.resolve_right fun o => e ((keys_eq_iff w).2 (pc.selfKeysEq o))
      rw [zero, ite_eq_right zero_ne_one, ite_eq_right zero_ne_one] at tok lam
      have off : ∀ k, k ≠ srcKeyOf w → k ≠ dstKeyOf w → after σ w k = σ k := fun k h1 h2 => by
        simp [after, h1, h2]
      have at_s : after σ w (srcKeyOf w) =
          ⟨(w srcBalPostW).toNat, (σ (srcKeyOf w)).withheld, (w srcLampPostW).toNat⟩ := by simp [after, e]
      have at_d : after σ w (dstKeyOf w) =
          ⟨(w dstBalPostW).toNat, (w dstWithheldPostW).toNat, (w dstLampPostW).toNat⟩ := by
        simp [after, Ne.symm e]
      have t := sum_two (f := fun k => (σ k).balance + (σ k).withheld)
        (g := fun k => (after σ w k).balance + (after σ w k).withheld) nd hs hd e
        fun k h1 h2 => by simp only [off k h1 h2]
      have l := sum_two (f := fun k => (σ k).lamports) (g := fun k => (after σ w k).lamports) nd hs hd e
        fun k h1 h2 => by simp only [off k h1 h2]
      simp only [at_s, at_d] at t l
      unfold tokens lamports
      constructor <;> omega
  else
    have hd : dstKeyOf w ∉ K := fun h => hs (both.2 h)
    have same : ∀ k ∈ K, after σ w k = σ k := fun k hk => by
      simp [after, show k ≠ srcKeyOf w from fun h => hs (h ▸ hk), show k ≠ dstKeyOf w from fun h => hd (h ▸ hk)]
    unfold tokens lamports
    constructor <;> congr 1 <;> exact List.map_congr_left fun k hk => by rw [same k hk]

/-- **Conservation over a slot's steps**: when the steps `ws` lead the accounts from `σ` to `σ'`, the
tokens held and withheld over distinct accounts `K`, and their lamports, are the same in both, if
every step has both its accounts in `K` or neither: `K` all the opened accounts, or those of one
mint (a step's two accounts have one mint, `PartialConservation.srcMint`, `dstMint`). -/
theorem runs_conserve {K : List Key} (nd : K.Nodup) : ∀ {ws : List (Nat → Word)} {σ σ' : Key → Acct},
    Runs σ ws σ' → (∀ w ∈ ws, srcKeyOf w ∈ K ↔ dstKeyOf w ∈ K) →
    tokens K σ' = tokens K σ ∧ lamports K σ' = lamports K σ
  | [], _, _, e, _ => by cases e; exact ⟨rfl, rfl⟩
  | w :: _, _, _, ⟨rd, h, rest⟩, both => by
    have one := step_conserves rd h nd (both w (List.mem_cons_self ..))
    have more := runs_conserve nd rest fun w' hw' => both w' (List.mem_cons_of_mem _ hw')
    exact ⟨more.1.trans one.1, more.2.trans one.2⟩

#assert_std_axioms runs_conserve

/-- The registered 94-word `WordCircuit` emitted as `solana_partial_token_conservation.wprg`. -/
def partialConservationStep : WordCircuit :=
  { numWords := 94, inputWords := 65, outputOffset := 59, outputWords := 6,
    andRows := partialConservationRows, mulRows := [] }

#guard partialConservationRows.length = 85

end PartialConservation
end SolanaLift
