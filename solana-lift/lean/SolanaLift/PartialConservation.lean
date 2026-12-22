-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Rows

/-!
# One step of Solana's builtin programs as word rows

`partialConservationStep`, a word circuit for the conservation section of Solana slot and span
receipts (`panzk-zkvm`'s `solana_slot::partial_zk`). One step is one top-level instruction, or one
transaction's fee; its first word says which:

* `0`: `Transfer` of the System program, signed by its source;
* `1`: `Transfer` or `TransferChecked` of SPL Token or Token-2022, by the source's owner or its
  delegate, of wrapped SOL (SPL Token only) or not, with the fee the mint's rate gives withheld at the
  destination (Token-2022 only);
* `2`: `CloseAccount` of either token program, by the account's close authority, or its owner when it
  has none;
* `3`: an instruction of the compute budget program, which moves nothing;
* `4`: the fee of a transaction, taken from its payer. No instruction asks for it, and without it no
  payer's lamports are accounted for: of the 2,852 System transfers signed at the top level of the eight
  slots from 482,658,301, one joins two accounts whose change over its slot is transfers alone.

A transfer may be from an account to itself.

* `partialConservationRows_sound`: a trace that satisfies the circuit is a `Step`;
  `partialConservationRows_complete`: from the 72 port words of one, `solveTrace` satisfies it.
* `runs_conserve`: over steps that each start where the one before left its accounts, the lamports of
  the accounts change by the fees alone, and the tokens held and withheld by the balances of closed
  accounts alone (which are wrapped SOL, paid out in lamports: `Step.closeEmpty`).

## Where the port words come from

The circuit reads words `0 .. 71` and knows nothing of their source. The receiver
(`PartialExecProof::verify`, Rust, not modelled here) computes every one of them: the accounts' words
before the step from their images before the slot, opened against the bank step's commitment, or from
the step before on that account; the mint's decimals, fee rate and hook from an image of the mint; the
instruction's words from the signed message; and the words after the step by the kind's arithmetic,
which the rows check. A word a kind does not use is zero.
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

/-! ## The words -/

-- The step and its accounts.
scoped notation "kindW"        => (0 : Nat)
scoped notation "srcKeyW"      => (1 : Nat)  -- 1..4
scoped notation "dstKeyW"      => (5 : Nat)  -- 5..8: the source again for kinds 3 and 4
scoped notation "srcProgW"     => (9 : Nat)  -- 9..12: the program owning the source
scoped notation "dstProgW"     => (13 : Nat) -- 13..16
scoped notation "authW"        => (17 : Nat) -- 17..20: a key that signed the message
scoped notation "amountW"      => (21 : Nat) -- the instruction's amount, or the fee
scoped notation "srcLampPreW"  => (22 : Nat)
scoped notation "dstLampPreW"  => (23 : Nat)
-- Token accounts (kind 1; the source's words also kind 2).
scoped notation "srcMintW"     => (24 : Nat) -- 24..27
scoped notation "dstMintW"     => (28 : Nat) -- 28..31
scoped notation "srcOwnerW"    => (32 : Nat) -- 32..35
scoped notation "altW"         => (36 : Nat) -- 36..39: the source's delegate; its close authority (kind 2)
scoped notation "altTagW"      => (40 : Nat) -- whether there is one
scoped notation "srcStateW"    => (41 : Nat) -- 1 = initialized, not frozen
scoped notation "dstStateW"    => (42 : Nat)
scoped notation "srcBalPreW"   => (43 : Nat)
scoped notation "dstBalPreW"   => (44 : Nat)
scoped notation "allowPreW"    => (45 : Nat) -- the delegate's allowance
scoped notation "srcWithheldW" => (46 : Nat) -- fees withheld in the source
scoped notation "dstWithheldPreW" => (47 : Nat)
-- The mint.
scoped notation "mintKeyW"     => (48 : Nat) -- 48..51
scoped notation "mintDecW"     => (52 : Nat)
scoped notation "ixDecW"       => (53 : Nat) -- the decimals a TransferChecked states
scoped notation "bpsW"         => (54 : Nat) -- the epoch's transfer fee, in 1/10,000
scoped notation "maxFeeW"      => (55 : Nat)
scoped notation "hookW"        => (56 : Nat) -- nonzero when the mint runs a transfer hook
-- Flags, 0 or 1.
scoped notation "token2022W"   => (57 : Nat)
scoped notation "checkedW"     => (58 : Nat)
scoped notation "useAltW"      => (59 : Nat) -- the authority is `altW`, not the owner
scoped notation "nativeW"      => (60 : Nat)
scoped notation "selfW"        => (61 : Nat) -- source and destination are one account
-- Kinds 0 and 3.
scoped notation "dataLenW"     => (62 : Nat) -- the bytes of data of a System source
scoped notation "budgetTagW"   => (63 : Nat) -- the compute budget instruction's first byte
-- After the step.
scoped notation "netW"         => (64 : Nat)
scoped notation "feeW"         => (65 : Nat) -- withheld at the destination
scoped notation "srcLampPostW" => (66 : Nat)
scoped notation "dstLampPostW" => (67 : Nat)
scoped notation "srcBalPostW"  => (68 : Nat)
scoped notation "dstBalPostW"  => (69 : Nat)
scoped notation "allowPostW"   => (70 : Nat)
scoped notation "dstWithheldPostW" => (71 : Nat)
-- Solved words: constants, masks (all ones when what they name holds, else zero).
scoped notation "oneW"         => (72 : Nat)
scoped notation "tenKW"        => (73 : Nat)
scoped notation "nineKW"       => (74 : Nat)
scoped notation "fourW"        => (75 : Nat)
scoped notation "mTokW"        => (76 : Nat)
scoped notation "mCloseW"      => (77 : Nat)
scoped notation "mBudgetW"     => (78 : Nat)
scoped notation "mFeeW"        => (79 : Nat)
scoped notation "mT22W"        => (80 : Nat)
scoped notation "mChkW"        => (81 : Nat)
scoped notation "mAltW"        => (82 : Nat)
scoped notation "mNatW"        => (83 : Nat)
scoped notation "mSelfW"       => (84 : Nat)
scoped notation "mCapW"        => (85 : Nat) -- the fee is the mint's maximum
-- Whether the two addresses differ.
scoped notation "d01W"         => (86 : Nat)
scoped notation "d23W"         => (87 : Nat)
scoped notation "diffW"        => (88 : Nat)
scoped notation "nzW"          => (89 : Nat)
scoped notation "nzPredW"      => (90 : Nat)
-- The fee: amount * bps + r = q * 10,000.
scoped notation "pLoW"         => (91 : Nat)
scoped notation "pHiW"         => (92 : Nat)
scoped notation "qW"           => (93 : Nat)
scoped notation "qLoW"         => (94 : Nat)
scoped notation "qHiW"         => (95 : Nat)
scoped notation "rW"           => (96 : Nat)
scoped notation "rSlackW"      => (97 : Nat)
scoped notation "bpsSlackW"    => (98 : Nat)
scoped notation "carryW"       => (99 : Nat)
scoped notation "otherW"       => (100 : Nat)
scoped notation "feeSlackW"    => (101 : Nat)
-- What moves: `m` for the part of an amount that leaves one account for another.
scoped notation "mAmtW"        => (102 : Nat)
scoped notation "mNetW"        => (103 : Nat)
scoped notation "mFeeAmtW"     => (104 : Nat)
scoped notation "tokOutW"      => (105 : Nat)
scoped notation "closeBalW"    => (106 : Nat)
scoped notation "balOutW"      => (107 : Nat)
scoped notation "balInW"       => (108 : Nat)
scoped notation "tokReqW"      => (109 : Nat)
scoped notation "tokRemW"      => (110 : Nat)
scoped notation "sysReqW"      => (111 : Nat)
scoped notation "sysRemW"      => (112 : Nat)
scoped notation "allowReqW"    => (113 : Nat)
scoped notation "allowRemW"    => (114 : Nat)
scoped notation "allowOutW"    => (115 : Nat)
scoped notation "mWrapW"       => (116 : Nat)
scoped notation "lampAW"       => (117 : Nat)
scoped notation "lampBW"       => (118 : Nat)
scoped notation "lampCW"       => (119 : Nat)
scoped notation "lampOutW"     => (120 : Nat)
scoped notation "lampDW"       => (121 : Nat)
scoped notation "lampInW"      => (122 : Nat)
scoped notation "mHeldW"       => (123 : Nat) -- a closed account that is not wrapped SOL
scoped notation "tokOneW"      => (124 : Nat)
scoped notation "srcLiveW"     => (125 : Nat)
scoped notation "dstLiveW"     => (126 : Nat)
scoped notation "budOneW"      => (127 : Nat)
scoped notation "tagPredW"     => (128 : Nat)
scoped notation "tagSlackW"    => (129 : Nat)

private def wd (i : Nat) : WordLin := WordLin.word i
private def ones : Word := BitVec.allOnes 64

/-! ## Rows and what they say -/

/-- Where the mask `g` is set, `a = b`. -/
def gate (g a b : WordLin) : WordAndRow := ⟨g, a.xor b, WordLin.const 0#64⟩
/-- `out` is `a` where the mask `g` is set, and zero elsewhere. -/
def pick (g a : WordLin) (out : Nat) : WordAndRow := ⟨g, a, wd out⟩
/-- `out = a ||| b`. -/
def orRow (a b : WordLin) (out : Nat) : WordAndRow := ⟨a, b, ((wd out).xor a).xor b⟩
/-- Word `m` is zero or all ones. -/
def maskRow (m : Nat) : WordAndRow := WordAndRow.eqLin (wd m) (WordLin.shift m (.sar 63))
/-- `b` is 0 or 1 and `m` its mask. -/
def flagRows (b m : Nat) : List WordAndRow :=
  [maskRow m, WordAndRow.eqLin (wd b) (WordLin.shift m (.srl 63))]
/-- `x + y = s + 2^64 c`. -/
def carryRows (x y s c : Nat) : List WordAndRow :=
  let sl (i : Nat) := WordLin.shift i (.sll 1)
  let sr (i : Nat) := WordLin.shift i (.srl 63)
  [⟨(sl y).xor (sl s), (sl x).xor (sl s),
    (((sl x).xor (sl y)).xor (sl s)).xor (((wd x).xor (wd y)).xor (wd s))⟩,
   ⟨(sr x).xor (sr s), (sr y).xor (sr s), (((sr x).xor (sr y)).xor (sr s)).xor (wd c)⟩]

/-- `m` is the mask of `P`. -/
def Mask (m : Word) (P : Prop) : Prop := (P ∧ m = ones) ∨ (¬P ∧ m = 0#64)

private theorem ones_and (x : Word) : ones &&& x = x := BitVec.allOnes_and
private theorem ones_ne : ones ≠ 0#64 := by decide

private theorem eq_iff_xor {a b : Word} : a ^^^ b = 0#64 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ b) h
    simpa [BitVec.xor_assoc] using this
  · rintro rfl; exact BitVec.xor_self

theorem gate_iff {g a b : WordLin} {w : Nat → Word} {P : Prop} (m : Mask (g.eval w) P) :
    (gate g a b).Sat w ↔ (P → a.eval w = b.eval w) := by
  rw [gate, WordAndRow.sat_iff]
  simp only [WordLin.eval_xor, WordLin.eval_const]
  rcases m with ⟨p, e⟩ | ⟨p, e⟩
  · rw [e, ones_and, eq_iff_xor]; exact ⟨fun h _ => h, fun h => h p⟩
  · rw [e, BitVec.zero_and]; exact ⟨fun _ q => absurd q p, fun _ => rfl⟩

theorem pick_iff {g a : WordLin} {o : Nat} {w : Nat → Word} {P : Prop} [Decidable P]
    (m : Mask (g.eval w) P) : (pick g a o).Sat w ↔ w o = if P then a.eval w else 0#64 := by
  rw [pick, WordAndRow.sat_iff]
  simp only [wd, WordLin.eval_word]
  rcases m with ⟨p, e⟩ | ⟨p, e⟩
  · rw [e, ones_and, ite_eq_left p]; exact eq_comm
  · rw [e, BitVec.zero_and, ite_eq_right p]; exact eq_comm

private theorem or_form (a b : Word) : (a &&& b) ^^^ a ^^^ b = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem orRow_iff {a b : WordLin} {o : Nat} {w : Nat → Word} :
    (orRow a b o).Sat w ↔ w o = a.eval w ||| b.eval w := by
  rw [orRow, WordAndRow.sat_iff, ← or_form]
  simp only [wd, WordLin.eval_xor, WordLin.eval_word]
  generalize a.eval w = a; generalize b.eval w = b; generalize w o = o
  have swap : ∀ x y : Word, (x = o ^^^ a ^^^ b) ↔ (o = x ^^^ a ^^^ b) := by
    intro x _
    constructor <;> (rintro rfl; apply BitVec.eq_of_getLsbD_eq; intro i _
                     simp only [BitVec.getLsbD_xor])
    · cases o.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
    · cases x.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  exact swap _ 0#64

private theorem or_zero_iff {a b : Word} : a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor <;>
      (apply BitVec.eq_of_getLsbD_eq
       intro i hi
       have bi := congrArg (fun z => z.getLsbD i) h
       simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at bi
       simp [bi.1, bi.2])
  · rintro ⟨rfl, rfl⟩; rfl

private theorem sar_mask (m : Word) : m = m.sshiftRight 63 ↔ m = 0#64 ∨ m = ones := by
  constructor
  · intro h
    have bit : ∀ i, i < 64 → m.getLsbD i = m.msb := by
      intro i hi
      have := congrArg (fun z => z.getLsbD i) h
      simp only [BitVec.getLsbD_sshiftRight] at this
      rw [this]
      if z : i = 0 then subst z; simp [BitVec.msb_eq_getLsbD_last]
      else simp [show ¬ 63 + i < 64 by omega, show ¬ 64 ≤ i by omega]
    cases c : m.msb with
    | false => left; apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [bit i hi, c]; simp
    | true => right; apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [bit i hi, c]; rw [ones, BitVec.getLsbD_allOnes]; simp [hi]
  · rintro (rfl | rfl) <;> decide

theorem maskRow_iff {m : Nat} {w : Nat → Word} : (maskRow m).Sat w ↔ w m = 0#64 ∨ w m = ones := by
  rw [maskRow, WordAndRow.sat_eqLin_iff]
  simp only [wd, WordLin.eval_word, WordLin.eval_shift]
  exact sar_mask _

theorem flagRows_iff {b m : Nat} {w : Nat → Word} :
    (∀ r ∈ flagRows b m, r.Sat w) ↔ (w b = 0#64 ∨ w b = 1#64) ∧ Mask (w m) (w b = 1#64) := by
  simp only [flagRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    maskRow_iff, WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word, WordLin.eval_shift]
  have z : (ShiftOp.srl 63).eval (0#64) = 0#64 := by decide
  have o : (ShiftOp.srl 63).eval ones = 1#64 := by decide
  have ne : (0#64 : Word) ≠ 1#64 := by decide
  constructor
  · rintro ⟨h | h, e⟩ <;> rw [h] at e
    · rw [z] at e; exact ⟨.inl e, .inr ⟨by rw [e]; exact ne, h⟩⟩
    · rw [o] at e; exact ⟨.inr e, .inl ⟨e, h⟩⟩
  · rintro ⟨b01, ⟨p, h⟩ | ⟨p, h⟩⟩
    · exact ⟨.inr h, by rw [h, o]; exact p⟩
    · exact ⟨.inl h, by rw [h, z]; exact b01.resolve_right p⟩

private theorem top01 (x : Word) : x >>> 63 = 0#64 ∨ x >>> 63 = 1#64 := by
  have lt : (x >>> 63).toNat < 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := x.isLt; omega
  rcases (by omega : (x >>> 63).toNat = 0 ∨ (x >>> 63).toNat = 1) with h | h
  · exact .inl (BitVec.eq_of_toNat_eq h)
  · exact .inr (BitVec.eq_of_toNat_eq h)

theorem carryRows_iff {x y s c : Nat} {w : Nat → Word} :
    (∀ r ∈ carryRows x y s c, r.Sat w) ↔
      (w x).toNat + (w y).toNat = (w s).toNat + 2 ^ 64 * (w c).toNat := by
  simp only [carryRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  have shl_xor : ∀ a b : Word, (a ^^^ b) <<< 1 = (a <<< 1) ^^^ (b <<< 1) := by
    intro a b
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor]
    cases decide (i < 64) <;> cases decide (i < 1) <;> simp
  have first : (⟨(WordLin.shift y (.sll 1)).xor (WordLin.shift s (.sll 1)),
        (WordLin.shift x (.sll 1)).xor (WordLin.shift s (.sll 1)),
        (((WordLin.shift x (.sll 1)).xor (WordLin.shift y (.sll 1))).xor (WordLin.shift s (.sll 1))).xor
          (((wd x).xor (wd y)).xor (wd s))⟩ : WordAndRow).Sat w ↔ w s = w x + w y := by
    have form : (⟨(WordLin.shift y (.sll 1)).xor (WordLin.shift s (.sll 1)),
        (WordLin.shift x (.sll 1)).xor (WordLin.shift s (.sll 1)),
        (((WordLin.shift x (.sll 1)).xor (WordLin.shift y (.sll 1))).xor (WordLin.shift s (.sll 1))).xor
          (((wd x).xor (wd y)).xor (wd s))⟩ : WordAndRow).Sat w ↔ Add64Eq (w x) (w y) (w s) := by
      simp only [WordAndRow.Sat, wd, WordLin.eval_xor, WordLin.eval_shift, WordLin.eval_word]
      change (((w y <<< 1 ^^^ w s <<< 1) &&& (w x <<< 1 ^^^ w s <<< 1)) ^^^
        (w x <<< 1 ^^^ w y <<< 1 ^^^ w s <<< 1 ^^^ (w x ^^^ w y ^^^ w s)) = 0#64) ↔ _
      unfold Add64Eq
      simp only [shl_xor, BitVec.xor_assoc]
    rw [form]
    exact ⟨add64_sound, fun e => by rw [e]; exact add64_complete _ _⟩
  -- With `s` the sum modulo `2^64`, the second row is `c = E`, `E` zero exactly without overflow.
  have second : w s = w x + w y →
      ((⟨((WordLin.shift x (.srl 63)).xor (WordLin.shift s (.srl 63))),
        ((WordLin.shift y (.srl 63)).xor (WordLin.shift s (.srl 63))),
        (((WordLin.shift x (.srl 63)).xor (WordLin.shift y (.srl 63))).xor
          (WordLin.shift s (.srl 63))).xor (wd c)⟩ : WordAndRow).Sat w ↔
      (w x).toNat + (w y).toNat = (w s).toNat + 2 ^ 64 * (w c).toNat) := by
    intro e
    have top := PanZk.Zkvm.CycleCounter.top_carry (w x) (w y)
    rw [WordAndRow.sat_iff]
    simp only [wd, WordLin.eval_xor, WordLin.eval_shift, WordLin.eval_word]
    change ((w x >>> 63 ^^^ w s >>> 63) &&& (w y >>> 63 ^^^ w s >>> 63) =
      w x >>> 63 ^^^ w y >>> 63 ^^^ w s >>> 63 ^^^ w c) ↔ _
    rw [← e] at top
    have sum : (w s).toNat = ((w x).toNat + (w y).toNat) % 2 ^ 64 := by rw [e, BitVec.toNat_add]
    have hx := (w x).isLt; have hy := (w y).isLt; have hc := (w c).isLt
    have solve : ∀ (a b u : Word), (a = b ^^^ u) ↔ u = a ^^^ b := by
      intro a b u
      constructor
      · rintro rfl; rw [BitVec.xor_comm b u, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      · rintro rfl; rw [BitVec.xor_comm a b, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [solve]
    generalize hE : (w x >>> 63 ^^^ w s >>> 63) &&& (w y >>> 63 ^^^ w s >>> 63) ^^^
      (w x >>> 63 ^^^ w y >>> 63 ^^^ w s >>> 63) = E at top ⊢
    have E01 : E = 0#64 ∨ E = 1#64 := by
      rw [← hE]
      rcases top01 (w x) with a | a <;> rcases top01 (w y) with b | b <;>
        rcases top01 (w s) with d | d <;> rw [a, b, d] <;> decide
    if lt : (w x).toNat + (w y).toNat < 2 ^ 64 then
      have z := top.mpr lt
      rw [Nat.mod_eq_of_lt lt] at sum
      constructor
      · intro h; rw [h, z, sum]; rfl
      · intro h; rw [z]; apply BitVec.eq_of_toNat_eq
        change (w c).toNat = 0; omega
    else
      have o : E = 1#64 := E01.resolve_left fun z => lt (top.mp z)
      constructor
      · intro h; rw [h, o]; change _ = _ + 2 ^ 64 * 1; omega
      · intro h; rw [o]; apply BitVec.eq_of_toNat_eq
        change (w c).toNat = 1; omega
  constructor
  · rintro ⟨h1, h2⟩; exact (second (first.1 h1)).1 h2
  · intro h
    have e : w s = w x + w y := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; have := (w s).isLt; omega
    exact ⟨first.2 e, (second e).2 h⟩

/-! ## The rows -/

-- Masks of kinds, as sums of the kinds' own.
private def isSys : WordLin :=
  ((((WordLin.const ones).xor (wd mTokW)).xor (wd mCloseW)).xor (wd mBudgetW)).xor (wd mFeeW)
/-- Kinds 1 and 2: the source is a token account. -/
private def isToken : WordLin := (wd mTokW).xor (wd mCloseW)
/-- Kinds 0 and 4: the source is a System account that signs. -/
private def isPayer : WordLin := isSys.xor (wd mFeeW)
private def isUnmoved : WordLin := (wd mCloseW).xor (wd mBudgetW)
private def isAlone : WordLin := (wd mBudgetW).xor (wd mFeeW)
private def no (m : Nat) : WordLin := (WordLin.const ones).xor (wd m)
private def isOther : WordLin := (WordLin.const ones).xor isToken
private def isSpl : WordLin := isToken.xor (wd mT22W)
private def byOwner : WordLin := isToken.xor (wd mAltW)
private def zero : WordLin := WordLin.const 0#64
private def lit (n : Nat) : WordLin := WordLin.const (BitVec.ofNat 64 n)

/-- `a` and `b` are one 32-byte string where `g` is set. -/
def gate4 (g : WordLin) (a b : Nat) : List WordAndRow := (List.range 4).map fun i => gate g (wd (a + i)) (wd (b + i))
def gateLit4 (g : WordLin) (a : Nat) (c : Nat → Word) : List WordAndRow :=
  (List.range 4).map fun i => gate g (wd (a + i)) (WordLin.const (c i))

def constRows : List WordAndRow :=
  [WordAndRow.eqLin (wd oneW) (lit 1), WordAndRow.eqLin (wd tenKW) (lit 10000),
   WordAndRow.eqLin (wd nineKW) (lit 9999), WordAndRow.eqLin (wd fourW) (lit 4)]

def kindRows : List WordAndRow :=
  [maskRow mTokW, maskRow mCloseW, maskRow mBudgetW, maskRow mFeeW,
   gate (wd mTokW) (wd kindW) (lit 1), gate (wd mCloseW) (wd kindW) (lit 2),
   gate (wd mBudgetW) (wd kindW) (lit 3), gate (wd mFeeW) (wd kindW) (lit 4), gate isSys (wd kindW) zero]

def modeRows : List WordAndRow :=
  flagRows token2022W mT22W ++ flagRows checkedW mChkW ++ flagRows useAltW mAltW ++
  flagRows nativeW mNatW ++ flagRows selfW mSelfW ++
  [gate (wd mT22W) isOther zero, gate (wd mChkW) (no mTokW) zero, gate (wd mAltW) isOther zero,
   gate (wd mNatW) isOther zero, gate (wd mNatW) (wd mT22W) zero,
   gate (wd mCloseW) (wd mSelfW) zero, gate isAlone (no mSelfW) zero]

/-- `selfW` says whether the two addresses are equal. -/
def keyRows : List WordAndRow :=
  [orRow ((wd (srcKeyW + 0)).xor (wd (dstKeyW + 0))) ((wd (srcKeyW + 1)).xor (wd (dstKeyW + 1))) d01W,
   orRow ((wd (srcKeyW + 2)).xor (wd (dstKeyW + 2))) ((wd (srcKeyW + 3)).xor (wd (dstKeyW + 3))) d23W,
   orRow (wd d01W) (wd d23W) diffW, orRow (wd diffW) (wd selfW) nzW,
   gate (wd mSelfW) (wd diffW) zero,
   gate (wd mSelfW) (wd dstLampPreW) (wd srcLampPreW), gate (wd mSelfW) (wd dstBalPreW) (wd srcBalPreW)] ++
  addRows nzPredW oneW nzW

/-- Programs, authority, account states, mint and instruction words. -/
def ruleRows : List WordAndRow :=
  gateLit4 (wd mT22W) srcProgW token2022Word ++ gateLit4 isSpl srcProgW splProgramWord ++
  gateLit4 isPayer srcProgW (fun _ => 0#64) ++ gate4 (wd mTokW) dstProgW srcProgW ++
  gate4 (wd mAltW) authW altW ++ gate4 byOwner authW srcOwnerW ++ gate4 isPayer authW srcKeyW ++
  gate4 (wd mTokW) srcMintW mintKeyW ++ gate4 (wd mTokW) dstMintW mintKeyW ++
  [gate (wd mAltW) (wd altTagW) (lit 1), gate (wd mCloseW) (wd altTagW) (wd useAltW),
   gate isToken (wd srcStateW) (lit 1), gate (wd mTokW) (wd dstStateW) (lit 1),
   gate (wd mChkW) (wd ixDecW) (wd mintDecW), gate (wd mTokW) (wd hookW) zero,
   gate (no mT22W) (wd bpsW) zero,
   gate isSys (wd dataLenW) zero, gate isUnmoved (wd amountW) zero,
   gate (wd mCloseW) (wd srcWithheldW) zero, gate (wd mHeldW) (wd srcBalPreW) zero,
   pick (wd mCloseW) (no mNatW) mHeldW,
   pick (wd mBudgetW) (wd oneW) budOneW] ++
  addRows tagPredW budOneW budgetTagW ++ addRows budgetTagW tagSlackW fourW

/-- The fee withheld: the rate's part of the amount rounded up, at most the mint's maximum. -/
def feeRows : List WordAndRow :=
  carryRows pLoW rW qLoW carryW ++ addRows pHiW carryW qHiW ++ addRows rW rSlackW nineKW ++
  addRows bpsW bpsSlackW tenKW ++
  [maskRow mCapW, gate (wd mCapW) (wd feeW) (wd maxFeeW), gate (no mCapW) (wd feeW) (wd qW),
   gate (wd mCapW) (wd otherW) (wd qW), gate (no mCapW) (wd otherW) (wd maxFeeW)] ++
  addRows feeSlackW feeW otherW ++ addRows netW feeW amountW

def feeMuls : List IntMul64Row :=
  [⟨wd amountW, wd bpsW, wd pLoW, wd pHiW⟩, ⟨wd qW, wd tenKW, wd qLoW, wd qHiW⟩]

/-- What the step moves, and the accounts after it. -/
def moveRows : List WordAndRow :=
  [pick (no mSelfW) (wd amountW) mAmtW, pick (no mSelfW) (wd netW) mNetW, pick (no mSelfW) (wd feeW) mFeeAmtW,
   pick (wd mTokW) (wd mAmtW) tokOutW, pick (wd mCloseW) (wd srcBalPreW) closeBalW,
   WordAndRow.eqLin (wd balOutW) ((wd tokOutW).xor (wd closeBalW)),
   pick (wd mTokW) (wd mNetW) balInW,
   pick (wd mTokW) (wd amountW) tokReqW, pick isSys (wd amountW) sysReqW,
   pick (wd mAltW) (wd amountW) allowReqW, pick (wd mAltW) (wd mAmtW) allowOutW,
   pick (wd mTokW) (wd mNatW) mWrapW,
   pick (isSys.xor (wd mWrapW)) (wd mAmtW) lampAW, pick (wd mCloseW) (wd srcLampPreW) lampBW,
   pick (wd mFeeW) (wd amountW) lampCW,
   WordAndRow.eqLin (wd lampOutW) (((wd lampAW).xor (wd lampBW)).xor (wd lampCW)),
   pick (isSys.xor (wd mWrapW)) (wd mNetW) lampDW,
   WordAndRow.eqLin (wd lampInW) ((wd lampDW).xor (wd lampBW)),
   pick (wd mTokW) (wd oneW) tokOneW] ++
  addRows tokRemW tokReqW srcBalPreW ++ addRows sysRemW sysReqW srcLampPreW ++
  addRows allowRemW allowReqW allowPreW ++ addRows allowPostW allowOutW allowPreW ++
  addRows srcBalPostW balOutW srcBalPreW ++ addRows dstBalPreW balInW dstBalPostW ++
  addRows dstWithheldPreW mFeeAmtW dstWithheldPostW ++
  addRows srcLampPostW lampOutW srcLampPreW ++ addRows dstLampPreW lampInW dstLampPostW ++
  addRows srcLiveW tokOneW srcLampPostW ++ addRows dstLiveW tokOneW dstLampPreW

def partialConservationRows : List WordAndRow :=
  constRows ++ kindRows ++ modeRows ++ keyRows ++ ruleRows ++ feeRows ++ moveRows

/-- The word circuit emitted as `solana_partial_token_conservation.wprg`. -/
def partialConservationStep : WordCircuit :=
  { numWords := 130, inputWords := 72, outputOffset := 64, outputWords := 8,
    andRows := partialConservationRows, mulRows := feeMuls }

/-! ## What a step is -/

/-- Token-2022's `calculate_fee`: `amount * bps / 10,000` rounded up, at most `max`. -/
def transferFee (amount bps max : Nat) : Nat := min ((amount * bps + 9999) / 10000) max

/-- The part of `amount` that leaves the account: none in a transfer to itself. -/
def moved (w : Nat → Word) (amount : Nat) : Nat := if w selfW = 1#64 then 0 else amount

/-- Lamports the step takes from its source. -/
def lampOut (w : Nat → Word) : Nat :=
  if w kindW = 0#64 ∨ (w kindW = 1#64 ∧ w nativeW = 1#64) then moved w (w amountW).toNat
  else if w kindW = 2#64 then (w srcLampPreW).toNat
  else if w kindW = 4#64 then (w amountW).toNat else 0

/-- Lamports the step gives its destination. -/
def lampIn (w : Nat → Word) : Nat :=
  if w kindW = 0#64 ∨ (w kindW = 1#64 ∧ w nativeW = 1#64) then moved w (w netW).toNat
  else if w kindW = 2#64 then (w srcLampPreW).toNat else 0

/-- Tokens the step takes from its source. -/
def balOut (w : Nat → Word) : Nat :=
  if w kindW = 1#64 then moved w (w amountW).toNat else if w kindW = 2#64 then (w srcBalPreW).toNat else 0

/-- Tokens the step gives its destination to spend. -/
def balIn (w : Nat → Word) : Nat := if w kindW = 1#64 then moved w (w netW).toNat else 0

def Bit (x : Word) : Prop := x = 0#64 ∨ x = 1#64
/-- Four words at `a` are `c`'s. -/
def Is4 (w : Nat → Word) (a : Nat) (c : Nat → Word) : Prop :=
  w (a + 0) = c 0 ∧ w (a + 1) = c 1 ∧ w (a + 2) = c 2 ∧ w (a + 3) = c 3
def Same4 (w : Nat → Word) (a b : Nat) : Prop := Is4 w a fun i => w (b + i)

instance (x : Word) : Decidable (Bit x) := inferInstanceAs (Decidable (_ ∨ _))
instance (w : Nat → Word) (a : Nat) (c : Nat → Word) : Decidable (Is4 w a c) := inferInstanceAs (Decidable (_ ∧ _))
instance (w : Nat → Word) (a b : Nat) : Decidable (Same4 w a b) := inferInstanceAs (Decidable (Is4 ..))

/-- **What a satisfying trace says**: which kind of step it is, the rules the program checks before
it, and the accounts after it. -/
structure Step (w : Nat → Word) : Prop where
  kind : w kindW = 0#64 ∨ w kindW = 1#64 ∨ w kindW = 2#64 ∨ w kindW = 3#64 ∨ w kindW = 4#64
  bits : Bit (w token2022W) ∧ Bit (w checkedW) ∧ Bit (w useAltW) ∧ Bit (w nativeW) ∧ Bit (w selfW)
  /-- Only token steps have a token program's modes; wrapped SOL is SPL Token's. -/
  modes : (w token2022W = 1#64 → w kindW = 1#64 ∨ w kindW = 2#64) ∧ (w checkedW = 1#64 → w kindW = 1#64) ∧
    (w useAltW = 1#64 → w kindW = 1#64 ∨ w kindW = 2#64) ∧
    (w nativeW = 1#64 → (w kindW = 1#64 ∨ w kindW = 2#64) ∧ w token2022W = 0#64)
  self : w selfW = 1#64 ↔ Same4 w srcKeyW dstKeyW
  /-- No account is closed into itself; a fee and a compute budget step name one account. -/
  selfKinds : (w kindW = 2#64 → w selfW = 0#64) ∧ (w kindW = 3#64 ∨ w kindW = 4#64 → w selfW = 1#64)
  selfPre : w selfW = 1#64 → w dstLampPreW = w srcLampPreW ∧ w dstBalPreW = w srcBalPreW
  /-- The token program owns both accounts of a transfer and a closed one; the System program owns a
  System transfer's source and a fee's payer. -/
  program : (w kindW = 1#64 ∨ w kindW = 2#64 →
      Is4 w srcProgW (if w token2022W = 1#64 then token2022Word else splProgramWord)) ∧
    (w kindW = 0#64 ∨ w kindW = 4#64 → Is4 w srcProgW fun _ => 0#64) ∧
    (w kindW = 1#64 → Same4 w dstProgW srcProgW)
  /-- The signer is the source itself, or a token account's owner, or its delegate or close authority. -/
  authority : (w kindW = 0#64 ∨ w kindW = 4#64 → Same4 w authW srcKeyW) ∧
    (w kindW = 1#64 ∨ w kindW = 2#64 → w useAltW = 0#64 → Same4 w authW srcOwnerW) ∧
    (w useAltW = 1#64 → w altTagW = 1#64 ∧ Same4 w authW altW)
  /-- An account with a close authority is closed by it alone. -/
  closeAuthority : w kindW = 2#64 → w altTagW = w useAltW
  states : (w kindW = 1#64 ∨ w kindW = 2#64 → w srcStateW = 1#64) ∧ (w kindW = 1#64 → w dstStateW = 1#64)
  mint : w kindW = 1#64 → Same4 w srcMintW mintKeyW ∧ Same4 w dstMintW mintKeyW ∧ w hookW = 0#64
  decimals : w checkedW = 1#64 → w ixDecW = w mintDecW
  /-- **The withheld fee is the mint's rate's.** -/
  fee : (w feeW).toNat = transferFee (w amountW).toNat (w bpsW).toNat (w maxFeeW).toNat
  rate : (w bpsW).toNat ≤ 10000 ∧ (w token2022W = 0#64 → w bpsW = 0#64)
  split : (w netW).toNat + (w feeW).toNat = (w amountW).toNat
  /-- A System source holds no data. -/
  plain : w kindW = 0#64 → w dataLenW = 0#64
  budgetTag : (w budgetTagW).toNat ≤ 4 ∧ (w kindW = 3#64 → 1 ≤ (w budgetTagW).toNat)
  unmoved : w kindW = 2#64 ∨ w kindW = 3#64 → w amountW = 0#64
  /-- A closed account holds no withheld fee, and no tokens unless it is wrapped SOL. -/
  closeEmpty : w kindW = 2#64 → w srcWithheldW = 0#64 ∧ (w nativeW = 0#64 → w srcBalPreW = 0#64)
  funds : (w kindW = 1#64 → (w amountW).toNat ≤ (w srcBalPreW).toNat) ∧
    (w kindW = 0#64 → (w amountW).toNat ≤ (w srcLampPreW).toNat)
  allowance : (w useAltW = 1#64 → (w amountW).toNat ≤ (w allowPreW).toNat) ∧
    (w allowPostW).toNat + (if w useAltW = 1#64 then moved w (w amountW).toNat else 0) = (w allowPreW).toNat
  srcBalance : (w srcBalPostW).toNat + balOut w = (w srcBalPreW).toNat
  dstBalance : (w dstBalPreW).toNat + balIn w = (w dstBalPostW).toNat
  dstWithheld : (w dstWithheldPreW).toNat + moved w (w feeW).toNat = (w dstWithheldPostW).toNat
  srcLamports : (w srcLampPostW).toNat + lampOut w = (w srcLampPreW).toNat
  dstLamports : (w dstLampPreW).toNat + lampIn w = (w dstLampPostW).toNat
  live : w kindW = 1#64 → 1 ≤ (w srcLampPostW).toNat ∧ 1 ≤ (w dstLampPreW).toNat

/-! ## The masks -/

/-- The solved constants and masks. -/
structure Masks (w : Nat → Word) : Prop where
  one : w oneW = 1#64
  tenK : w tenKW = 10000#64
  nineK : w nineKW = 9999#64
  four : w fourW = 4#64
  kind : w kindW = 0#64 ∨ w kindW = 1#64 ∨ w kindW = 2#64 ∨ w kindW = 3#64 ∨ w kindW = 4#64
  tok : Mask (w mTokW) (w kindW = 1#64)
  close : Mask (w mCloseW) (w kindW = 2#64)
  budget : Mask (w mBudgetW) (w kindW = 3#64)
  fee : Mask (w mFeeW) (w kindW = 4#64)

private theorem masks_iff {w : Nat → Word} :
    ((∀ r ∈ constRows, r.Sat w) ∧ ∀ r ∈ kindRows, r.Sat w) ↔ Masks w := by
  have sat : ∀ (g a b : WordLin), (gate g a b).Sat w ↔ g.eval w &&& (a.eval w ^^^ b.eval w) = 0#64 := by
    intro g a b; rw [gate, WordAndRow.sat_iff]; simp only [WordLin.eval_xor, WordLin.eval_const]
  simp only [constRows, kindRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, WordAndRow.sat_eqLin_iff, maskRow_iff, sat, wd, lit, zero, isSys, WordLin.eval_word, WordLin.eval_const,
    WordLin.eval_xor]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, t, l, u, f, r1, r2, r3, r4, r5⟩
    have eq : ∀ {x y : Word}, ones &&& (x ^^^ y) = 0#64 → x = y := fun h => by
      rw [ones_and, eq_iff_xor] at h; exact h
    rcases t with t | t <;> rcases l with l | l <;> rcases u with u | u <;> rcases f with f | f <;>
      rw [t] at r1 r5 <;> rw [l] at r2 r5 <;> rw [u] at r3 r5 <;> rw [f] at r4 r5
    case inl.inl.inl.inl =>
      have k : w kindW = 0#64 := by
        rw [show ones ^^^ 0#64 ^^^ 0#64 ^^^ 0#64 ^^^ 0#64 = ones by decide] at r5; exact eq r5
      exact ⟨a, b, c, d, .inl k, .inr ⟨by rw [k]; decide, t⟩, .inr ⟨by rw [k]; decide, l⟩,
        .inr ⟨by rw [k]; decide, u⟩, .inr ⟨by rw [k]; decide, f⟩⟩
    case inr.inl.inl.inl =>
      have k := eq r1
      exact ⟨a, b, c, d, .inr (.inl k), .inl ⟨k, t⟩, .inr ⟨by rw [k]; decide, l⟩,
        .inr ⟨by rw [k]; decide, u⟩, .inr ⟨by rw [k]; decide, f⟩⟩
    case inl.inr.inl.inl =>
      have k := eq r2
      exact ⟨a, b, c, d, .inr (.inr (.inl k)), .inr ⟨by rw [k]; decide, t⟩, .inl ⟨k, l⟩,
        .inr ⟨by rw [k]; decide, u⟩, .inr ⟨by rw [k]; decide, f⟩⟩
    case inl.inl.inr.inl =>
      have k := eq r3
      exact ⟨a, b, c, d, .inr (.inr (.inr (.inl k))), .inr ⟨by rw [k]; decide, t⟩,
        .inr ⟨by rw [k]; decide, l⟩, .inl ⟨k, u⟩, .inr ⟨by rw [k]; decide, f⟩⟩
    case inl.inl.inl.inr =>
      have k := eq r4
      exact ⟨a, b, c, d, .inr (.inr (.inr (.inr k))), .inr ⟨by rw [k]; decide, t⟩,
        .inr ⟨by rw [k]; decide, l⟩, .inr ⟨by rw [k]; decide, u⟩, .inl ⟨k, f⟩⟩
    all_goals
      exfalso
      first
        | exact absurd ((eq r1).symm.trans (eq r2)) (by decide)
        | exact absurd ((eq r1).symm.trans (eq r3)) (by decide)
        | exact absurd ((eq r1).symm.trans (eq r4)) (by decide)
        | exact absurd ((eq r2).symm.trans (eq r3)) (by decide)
        | exact absurd ((eq r2).symm.trans (eq r4)) (by decide)
        | exact absurd ((eq r3).symm.trans (eq r4)) (by decide)
  · rintro ⟨a, b, c, d, k, t, l, u, f⟩
    refine ⟨⟨a, b, c, d⟩, ?_⟩
    rcases k with k | k | k | k | k <;> rw [k] at t l u f ⊢ <;>
      (rcases t with ⟨p, t⟩ | ⟨p, t⟩ <;> first | exact absurd p (by decide) | skip) <;>
      (rcases l with ⟨p, l⟩ | ⟨p, l⟩ <;> first | exact absurd p (by decide) | skip) <;>
      (rcases u with ⟨p, u⟩ | ⟨p, u⟩ <;> first | exact absurd p (by decide) | skip) <;>
      (rcases f with ⟨p, f⟩ | ⟨p, f⟩ <;> first | exact absurd p (by decide) | skip) <;>
      rw [t, l, u, f] <;> decide

/-- A property of the kind's five values and the masks they give. -/
private theorem Masks.cases {w : Nat → Word} (M : Masks w) {Q : Word → Word → Word → Word → Word → Prop}
    (h0 : Q 0#64 0#64 0#64 0#64 0#64) (h1 : Q 1#64 ones 0#64 0#64 0#64) (h2 : Q 2#64 0#64 ones 0#64 0#64)
    (h3 : Q 3#64 0#64 0#64 ones 0#64) (h4 : Q 4#64 0#64 0#64 0#64 ones) :
    Q (w kindW) (w mTokW) (w mCloseW) (w mBudgetW) (w mFeeW) := by
  obtain ⟨-, -, -, -, k, t, l, u, f⟩ := M
  rcases k with k | k | k | k | k <;> rw [k] at t l u f ⊢ <;>
    (rcases t with ⟨p, t⟩ | ⟨p, t⟩ <;> first | exact absurd p (by decide) | skip) <;>
    (rcases l with ⟨p, l⟩ | ⟨p, l⟩ <;> first | exact absurd p (by decide) | skip) <;>
    (rcases u with ⟨p, u⟩ | ⟨p, u⟩ <;> first | exact absurd p (by decide) | skip) <;>
    (rcases f with ⟨p, f⟩ | ⟨p, f⟩ <;> first | exact absurd p (by decide) | skip) <;>
    rw [t, l, u, f] <;> assumption

instance (m : Word) (P : Prop) [Decidable P] : Decidable (Mask m P) := inferInstanceAs (Decidable (_ ∨ _))

private theorem Mask.not {m : Word} {P : Prop} (h : Mask m P) : Mask (ones ^^^ m) (¬P) := by
  rcases h with ⟨p, e⟩ | ⟨p, e⟩ <;> rw [e]
  · exact .inr ⟨fun n => n p, by decide⟩
  · exact .inl ⟨p, by decide⟩

private theorem Mask.sub {a b : Word} {P Q : Prop} (h : Mask a P) (k : Mask b Q) (sub : Q → P) :
    Mask (a ^^^ b) (P ∧ ¬Q) := by
  rcases h with ⟨p, e⟩ | ⟨p, e⟩ <;> rcases k with ⟨q, d⟩ | ⟨q, d⟩ <;> rw [e, d]
  · exact .inr ⟨fun n => n.2 q, by decide⟩
  · exact .inl ⟨⟨p, q⟩, by decide⟩
  · exact absurd (sub q) p
  · exact .inr ⟨fun n => p n.1, by decide⟩

section
variable {w : Nat → Word} (M : Masks w)
include M

private theorem Masks.sys : Mask (isSys.eval w) (w kindW = 0#64) := by
  simp only [isSys, wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const]
  exact M.cases (Q := fun k t l u f => Mask (ones ^^^ t ^^^ l ^^^ u ^^^ f) (k = 0#64))
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem Masks.token : Mask (isToken.eval w) (w kindW = 1#64 ∨ w kindW = 2#64) := by
  simp only [isToken, wd, WordLin.eval_xor, WordLin.eval_word]
  exact M.cases (Q := fun k t l _ _ => Mask (t ^^^ l) (k = 1#64 ∨ k = 2#64))
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem Masks.payer : Mask (isPayer.eval w) (w kindW = 0#64 ∨ w kindW = 4#64) := by
  simp only [isPayer, isSys, wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const]
  exact M.cases (Q := fun k t l u f => Mask (ones ^^^ t ^^^ l ^^^ u ^^^ f ^^^ f) (k = 0#64 ∨ k = 4#64))
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem Masks.unmoved : Mask (isUnmoved.eval w) (w kindW = 2#64 ∨ w kindW = 3#64) := by
  simp only [isUnmoved, wd, WordLin.eval_xor, WordLin.eval_word]
  exact M.cases (Q := fun k _ l u _ => Mask (l ^^^ u) (k = 2#64 ∨ k = 3#64))
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem Masks.alone : Mask (isAlone.eval w) (w kindW = 3#64 ∨ w kindW = 4#64) := by
  simp only [isAlone, wd, WordLin.eval_xor, WordLin.eval_word]
  exact M.cases (Q := fun k _ _ u f => Mask (u ^^^ f) (k = 3#64 ∨ k = 4#64))
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem Masks.other : Mask (isOther.eval w) (¬(w kindW = 1#64 ∨ w kindW = 2#64)) := by
  simp only [isOther, WordLin.eval_xor, WordLin.eval_const]; exact M.token.not
end

private theorem mask_zero {m : Word} {P : Prop} (h : Mask m P) : m = 0#64 ↔ ¬P := by
  rcases h with ⟨p, e⟩ | ⟨p, e⟩ <;> rw [e]
  · exact ⟨fun h => absurd h ones_ne, fun n => absurd p n⟩
  · exact ⟨fun _ => p, fun _ => rfl⟩

/-- What the mode rows say: the flags are bits with their masks, and which kinds they belong to. -/
structure Modes (w : Nat → Word) : Prop where
  bits : Bit (w token2022W) ∧ Bit (w checkedW) ∧ Bit (w useAltW) ∧ Bit (w nativeW) ∧ Bit (w selfW)
  t22 : Mask (w mT22W) (w token2022W = 1#64)
  chk : Mask (w mChkW) (w checkedW = 1#64)
  alt : Mask (w mAltW) (w useAltW = 1#64)
  nat : Mask (w mNatW) (w nativeW = 1#64)
  self : Mask (w mSelfW) (w selfW = 1#64)
  t22K : w token2022W = 1#64 → w kindW = 1#64 ∨ w kindW = 2#64
  chkK : w checkedW = 1#64 → w kindW = 1#64
  altK : w useAltW = 1#64 → w kindW = 1#64 ∨ w kindW = 2#64
  natK : w nativeW = 1#64 → w kindW = 1#64 ∨ w kindW = 2#64
  natS : w nativeW = 1#64 → w token2022W ≠ 1#64
  closeS : w kindW = 2#64 → w selfW ≠ 1#64
  aloneS : w kindW = 3#64 ∨ w kindW = 4#64 → w selfW = 1#64

private theorem modes_iff {w : Nat → Word} (M : Masks w) : (∀ r ∈ modeRows, r.Sat w) ↔ Modes w := by
  have ev : ∀ i, (wd i).eval w = w i := fun i => by rw [wd, WordLin.eval_word]
  have ze : zero.eval w = 0#64 := by rw [zero, WordLin.eval_const]
  have nev : ∀ i, (no i).eval w = ones ^^^ w i := fun i => by
    simp only [no, wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const]
  simp only [modeRows, List.forall_mem_append, flagRows_iff, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨b1, m1⟩, b2, m2⟩, b3, m3⟩, b4, m4⟩, b5, m5⟩, r1, r2, r3, r4, r5, r6, r7⟩
    rw [gate_iff (by rw [ev]; exact m1), ze, mask_zero M.other, Classical.not_not] at r1
    rw [gate_iff (by rw [ev]; exact m2), ze, nev, mask_zero M.tok.not, Classical.not_not] at r2
    rw [gate_iff (by rw [ev]; exact m3), ze, mask_zero M.other, Classical.not_not] at r3
    rw [gate_iff (by rw [ev]; exact m4), ze, mask_zero M.other, Classical.not_not] at r4
    rw [gate_iff (by rw [ev]; exact m4), ze, ev, mask_zero m1] at r5
    rw [gate_iff (by rw [ev]; exact M.close), ze, ev, mask_zero m5] at r6
    rw [gate_iff M.alone, ze, nev, mask_zero m5.not, Classical.not_not] at r7
    exact ⟨⟨b1, b2, b3, b4, b5⟩, m1, m2, m3, m4, m5, r1, r2, r3, r4, r5, r6, r7⟩
  · rintro ⟨⟨b1, b2, b3, b4, b5⟩, m1, m2, m3, m4, m5, r1, r2, r3, r4, r5, r6, r7⟩
    refine ⟨⟨⟨⟨⟨⟨b1, m1⟩, b2, m2⟩, b3, m3⟩, b4, m4⟩, b5, m5⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [gate_iff (by rw [ev]; exact m1), ze, mask_zero M.other, Classical.not_not]
    · rwa [gate_iff (by rw [ev]; exact m2), ze, nev, mask_zero M.tok.not, Classical.not_not]
    · rwa [gate_iff (by rw [ev]; exact m3), ze, mask_zero M.other, Classical.not_not]
    · rwa [gate_iff (by rw [ev]; exact m4), ze, mask_zero M.other, Classical.not_not]
    · rwa [gate_iff (by rw [ev]; exact m4), ze, ev, mask_zero m1]
    · rwa [gate_iff (by rw [ev]; exact M.close), ze, ev, mask_zero m5]
    · rwa [gate_iff M.alone, ze, nev, mask_zero m5.not, Classical.not_not]

/-! ## What each group of rows says, given the masks -/

private theorem all4 {P : Nat → Prop} : (∀ i, i < 4 → P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
  · rintro ⟨a, b, c, d⟩ i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> assumption

private theorem gate4_iff {g : WordLin} {a b : Nat} {w : Nat → Word} {P : Prop} (m : Mask (g.eval w) P) :
    (∀ r ∈ gate4 g a b, r.Sat w) ↔ (P → Same4 w a b) := by
  simp only [gate4, Transfer.forall_range_map, gate_iff m, wd, WordLin.eval_word, Same4, Is4]
  rw [← all4 (P := fun i => w (a + i) = w (b + i))]
  exact ⟨fun h p i hi => h i hi p, fun h i hi p => h p i hi⟩

private theorem gateLit4_iff {g : WordLin} {a : Nat} {c : Nat → Word} {w : Nat → Word} {P : Prop}
    (m : Mask (g.eval w) P) : (∀ r ∈ gateLit4 g a c, r.Sat w) ↔ (P → Is4 w a c) := by
  simp only [gateLit4, Transfer.forall_range_map, gate_iff m, wd, WordLin.eval_word, WordLin.eval_const, Is4]
  rw [← all4 (P := fun i => w (a + i) = c i)]
  exact ⟨fun h p i hi => h i hi p, fun h i hi p => h p i hi⟩

private theorem mask_word {m : Nat} {w : Nat → Word} {P : Prop} (h : Mask (w m) P) : Mask ((wd m).eval w) P := by
  rw [wd, WordLin.eval_word]; exact h
private theorem mask_no {m : Nat} {w : Nat → Word} {P : Prop} (h : Mask (w m) P) : Mask ((no m).eval w) (¬P) := by
  simp only [no, wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const]; exact h.not

/-- A mask picked by a mask is the mask of both. -/
private theorem mask_pick {m a : Word} {P Q : Prop} [Decidable P] (h : Mask a Q) (e : m = if P then a else 0#64) :
    Mask m (P ∧ Q) := by
  rw [e]
  if p : P then
    rw [ite_eq_left p]
    rcases h with ⟨q, h⟩ | ⟨q, h⟩
    · exact .inl ⟨⟨p, q⟩, h⟩
    · exact .inr ⟨fun n => q n.2, h⟩
  else rw [ite_eq_right p]; exact .inr ⟨fun n => p n.1, rfl⟩

structure Keys (w : Nat → Word) : Prop where
  d01 : w d01W = (w (srcKeyW + 0) ^^^ w (dstKeyW + 0)) ||| (w (srcKeyW + 1) ^^^ w (dstKeyW + 1))
  d23 : w d23W = (w (srcKeyW + 2) ^^^ w (dstKeyW + 2)) ||| (w (srcKeyW + 3) ^^^ w (dstKeyW + 3))
  diff : w diffW = w d01W ||| w d23W
  nz : w nzW = w diffW ||| w selfW
  same : w selfW = 1#64 → w diffW = 0#64
  lamp : w selfW = 1#64 → w dstLampPreW = w srcLampPreW
  bal : w selfW = 1#64 → w dstBalPreW = w srcBalPreW
  pred : (w nzW).toNat = (w nzPredW).toNat + (w oneW).toNat

private theorem keys_iff {w : Nat → Word} (N : Modes w) : (∀ r ∈ keyRows, r.Sat w) ↔ Keys w := by
  simp only [keyRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, orRow_iff, gate_iff (mask_word N.self), addRows_iff]
  simp only [wd, zero, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const]
  exact ⟨fun ⟨⟨a, b, c, d, e, f, g⟩, h⟩ => ⟨a, b, c, d, e, f, g, h⟩,
    fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨⟨a, b, c, d, e, f, g⟩, h⟩⟩

/-- The addresses are equal exactly where the flag is set. -/
private theorem Keys.self_iff {w : Nat → Word} (M : Masks w) (N : Modes w) (K : Keys w) :
    w selfW = 1#64 ↔ Same4 w srcKeyW dstKeyW := by
  have zero_iff : w diffW = 0#64 ↔ Same4 w srcKeyW dstKeyW := by
    rw [K.diff, or_zero_iff, K.d01, K.d23, or_zero_iff, or_zero_iff]
    simp only [eq_iff_xor, Same4, Is4, and_assoc]
  constructor
  · intro s; exact zero_iff.1 (K.same s)
  · intro s
    refine N.bits.2.2.2.2.resolve_left fun z => ?_
    have nz := K.nz
    rw [zero_iff.2 s, z] at nz
    have p := K.pred
    rw [nz, M.one] at p
    exact absurd p (by simp)

structure Rules (w : Nat → Word) : Prop where
  prog22 : w token2022W = 1#64 → Is4 w srcProgW token2022Word
  progSpl : (w kindW = 1#64 ∨ w kindW = 2#64) ∧ ¬w token2022W = 1#64 → Is4 w srcProgW splProgramWord
  progSys : w kindW = 0#64 ∨ w kindW = 4#64 → Is4 w srcProgW fun _ => 0#64
  progDst : w kindW = 1#64 → Same4 w dstProgW srcProgW
  authAlt : w useAltW = 1#64 → Same4 w authW altW
  authOwner : (w kindW = 1#64 ∨ w kindW = 2#64) ∧ ¬w useAltW = 1#64 → Same4 w authW srcOwnerW
  authSrc : w kindW = 0#64 ∨ w kindW = 4#64 → Same4 w authW srcKeyW
  mintSrc : w kindW = 1#64 → Same4 w srcMintW mintKeyW
  mintDst : w kindW = 1#64 → Same4 w dstMintW mintKeyW
  altTag : w useAltW = 1#64 → w altTagW = 1#64
  closeTag : w kindW = 2#64 → w altTagW = w useAltW
  srcState : w kindW = 1#64 ∨ w kindW = 2#64 → w srcStateW = 1#64
  dstState : w kindW = 1#64 → w dstStateW = 1#64
  decimals : w checkedW = 1#64 → w ixDecW = w mintDecW
  hook : w kindW = 1#64 → w hookW = 0#64
  bps : ¬w token2022W = 1#64 → w bpsW = 0#64
  dataLen : w kindW = 0#64 → w dataLenW = 0#64
  amount : w kindW = 2#64 ∨ w kindW = 3#64 → w amountW = 0#64
  withheld : w kindW = 2#64 → w srcWithheldW = 0#64
  empty : w kindW = 2#64 ∧ ¬w nativeW = 1#64 → w srcBalPreW = 0#64
  held : w mHeldW = if w kindW = 2#64 then ones ^^^ w mNatW else 0#64
  budOne : w budOneW = if w kindW = 3#64 then w oneW else 0#64
  tagLow : (w budgetTagW).toNat = (w tagPredW).toNat + (w budOneW).toNat
  tagHigh : (w fourW).toNat = (w budgetTagW).toNat + (w tagSlackW).toNat

private theorem rules_iff {w : Nat → Word} (M : Masks w) (N : Modes w) : (∀ r ∈ ruleRows, r.Sat w) ↔ Rules w := by
  have spl : Mask (isSpl.eval w) ((w kindW = 1#64 ∨ w kindW = 2#64) ∧ ¬w token2022W = 1#64) := by
    have := M.token.sub N.t22 N.t22K
    simpa only [isSpl, wd, WordLin.eval_xor, WordLin.eval_word] using this
  have own : Mask (byOwner.eval w) ((w kindW = 1#64 ∨ w kindW = 2#64) ∧ ¬w useAltW = 1#64) := by
    have := M.token.sub N.alt N.altK
    simpa only [byOwner, wd, WordLin.eval_xor, WordLin.eval_word] using this
  have nn : (no mNatW).eval w = ones ^^^ w mNatW := by
    simp only [no, wd, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const]
  have heldGate : w mHeldW = (if w kindW = 2#64 then ones ^^^ w mNatW else 0#64) →
      ((gate (wd mHeldW) (wd srcBalPreW) zero).Sat w ↔
        (w kindW = 2#64 ∧ ¬w nativeW = 1#64 → w srcBalPreW = 0#64)) := by
    intro e
    rw [gate_iff (mask_word (mask_pick N.nat.not e))]
    simp only [wd, zero, WordLin.eval_word, WordLin.eval_const]
  simp only [ruleRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, gateLit4_iff (mask_word N.t22), gateLit4_iff spl, gateLit4_iff M.payer,
    gate4_iff (mask_word M.tok), gate4_iff (mask_word N.alt), gate4_iff own, gate4_iff M.payer,
    gate_iff (mask_word N.alt), gate_iff (mask_word M.close), gate_iff M.token, gate_iff (mask_word M.tok),
    gate_iff (mask_word N.chk), gate_iff (mask_no N.t22), gate_iff M.sys, gate_iff M.unmoved,
    pick_iff (mask_word M.close), pick_iff (mask_word M.budget), addRows_iff, nn]
  simp only [wd, zero, lit, WordLin.eval_word, WordLin.eval_const] at heldGate ⊢
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j, k, l, m, n, o, p, q, r, s, t, u, v⟩, x⟩, y⟩
    exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, (heldGate u).1 t, u, v, x, y⟩
  · rintro ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, x, y⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j, k, l, m, n, o, p, q, r, s, (heldGate u).2 t, u, v⟩, x⟩, y⟩

structure Fees (w : Nat → Word) : Prop where
  sum : (w pLoW).toNat + (w rW).toNat = (w qLoW).toNat + 2 ^ 64 * (w carryW).toNat
  high : (w qHiW).toNat = (w pHiW).toNat + (w carryW).toNat
  small : (w nineKW).toNat = (w rW).toNat + (w rSlackW).toNat
  rate : (w tenKW).toNat = (w bpsW).toNat + (w bpsSlackW).toNat
  /-- The fee is the smaller of the rate's part and the maximum, the other word the larger. -/
  least : (w feeW = w maxFeeW ∧ w otherW = w qW ∧ w mCapW = ones) ∨ (w feeW = w qW ∧ w otherW = w maxFeeW ∧ w mCapW = 0#64)
  slack : (w otherW).toNat = (w feeSlackW).toNat + (w feeW).toNat
  split : (w amountW).toNat = (w netW).toNat + (w feeW).toNat
  product : (w amountW).toNat * (w bpsW).toNat = (w pLoW).toNat + 2 ^ 64 * (w pHiW).toNat
  whole : (w qW).toNat * (w tenKW).toNat = (w qLoW).toNat + 2 ^ 64 * (w qHiW).toNat

private theorem fees_iff {w : Nat → Word} :
    ((∀ r ∈ feeRows, r.Sat w) ∧ ∀ r ∈ feeMuls, r.Sat w) ↔ Fees w := by
  have gates : ((maskRow mCapW).Sat w ∧ (gate (wd mCapW) (wd feeW) (wd maxFeeW)).Sat w ∧
      (gate (no mCapW) (wd feeW) (wd qW)).Sat w ∧ (gate (wd mCapW) (wd otherW) (wd qW)).Sat w ∧
      (gate (no mCapW) (wd otherW) (wd maxFeeW)).Sat w) ↔
      ((w feeW = w maxFeeW ∧ w otherW = w qW ∧ w mCapW = ones) ∨
        (w feeW = w qW ∧ w otherW = w maxFeeW ∧ w mCapW = 0#64)) := by
    have iffs : ∀ {P : Prop}, Mask (w mCapW) P → ∀ a b,
        ((gate (wd mCapW) (wd a) (wd b)).Sat w ↔ (P → w a = w b)) ∧
        ((gate (no mCapW) (wd a) (wd b)).Sat w ↔ (¬P → w a = w b)) := by
      intro P m a b
      rw [gate_iff (mask_word m), gate_iff (mask_no m)]
      simp only [wd, WordLin.eval_word, and_self]
    rw [maskRow_iff]
    constructor
    · rintro ⟨z | o, a, b, c, d⟩
      · have m : Mask (w mCapW) False := .inr ⟨id, z⟩
        exact .inr ⟨(iffs m _ _).2.1 b id, (iffs m _ _).2.1 d id, z⟩
      · have m : Mask (w mCapW) True := .inl ⟨trivial, o⟩
        exact .inl ⟨(iffs m _ _).1.1 a trivial, (iffs m _ _).1.1 c trivial, o⟩
    · rintro (⟨a, c, o⟩ | ⟨b, d, z⟩)
      · have m : Mask (w mCapW) True := .inl ⟨trivial, o⟩
        exact ⟨.inr o, (iffs m _ _).1.2 fun _ => a, (iffs m _ _).2.2 fun n => absurd trivial n,
          (iffs m _ _).1.2 fun _ => c, (iffs m _ _).2.2 fun n => absurd trivial n⟩
      · have m : Mask (w mCapW) False := .inr ⟨id, z⟩
        exact ⟨.inl z, (iffs m _ _).1.2 False.elim, (iffs m _ _).2.2 fun _ => b,
          (iffs m _ _).1.2 False.elim, (iffs m _ _).2.2 fun _ => d⟩
  simp only [feeRows, feeMuls, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, addRows_iff, carryRows_iff, gates, IntMul64Row.Sat]
  simp only [wd, WordLin.eval_word]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h, i⟩; exact ⟨a, b, c, d, e, f, g, h, i⟩
  · rintro ⟨a, b, c, d, e, f, g, h, i⟩; exact ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h, i⟩

/-- Lamports move with the amount: a System transfer, or one of wrapped SOL. -/
abbrev Carries (w : Nat → Word) : Prop := w kindW = 0#64 ∨ (w kindW = 1#64 ∧ w nativeW = 1#64)

/-- The solved amounts. -/
structure Picks (w : Nat → Word) : Prop where
  mAmt : w mAmtW = if ¬w selfW = 1#64 then w amountW else 0#64
  mNet : w mNetW = if ¬w selfW = 1#64 then w netW else 0#64
  mFee : w mFeeAmtW = if ¬w selfW = 1#64 then w feeW else 0#64
  tokOut : w tokOutW = if w kindW = 1#64 then w mAmtW else 0#64
  closeBal : w closeBalW = if w kindW = 2#64 then w srcBalPreW else 0#64
  balOut : w balOutW = w tokOutW ^^^ w closeBalW
  balIn : w balInW = if w kindW = 1#64 then w mNetW else 0#64
  tokReq : w tokReqW = if w kindW = 1#64 then w amountW else 0#64
  sysReq : w sysReqW = if w kindW = 0#64 then w amountW else 0#64
  allowReq : w allowReqW = if w useAltW = 1#64 then w amountW else 0#64
  allowOut : w allowOutW = if w useAltW = 1#64 then w mAmtW else 0#64
  wrap : w mWrapW = if w kindW = 1#64 then w mNatW else 0#64
  lampA : w lampAW = if Carries w then w mAmtW else 0#64
  lampB : w lampBW = if w kindW = 2#64 then w srcLampPreW else 0#64
  lampC : w lampCW = if w kindW = 4#64 then w amountW else 0#64
  lampOut : w lampOutW = w lampAW ^^^ w lampBW ^^^ w lampCW
  lampD : w lampDW = if Carries w then w mNetW else 0#64
  lampIn : w lampInW = w lampDW ^^^ w lampBW
  tokOne : w tokOneW = if w kindW = 1#64 then w oneW else 0#64

/-- The solved amounts, and the sums they enter. -/
structure Moves (w : Nat → Word) : Prop where
  picks : Picks w
  tokFunds : (w srcBalPreW).toNat = (w tokRemW).toNat + (w tokReqW).toNat
  sysFunds : (w srcLampPreW).toNat = (w sysRemW).toNat + (w sysReqW).toNat
  allowFunds : (w allowPreW).toNat = (w allowRemW).toNat + (w allowReqW).toNat
  allowPost : (w allowPreW).toNat = (w allowPostW).toNat + (w allowOutW).toNat
  srcBal : (w srcBalPreW).toNat = (w srcBalPostW).toNat + (w balOutW).toNat
  dstBal : (w dstBalPostW).toNat = (w dstBalPreW).toNat + (w balInW).toNat
  dstWithheld : (w dstWithheldPostW).toNat = (w dstWithheldPreW).toNat + (w mFeeAmtW).toNat
  srcLamp : (w srcLampPreW).toNat = (w srcLampPostW).toNat + (w lampOutW).toNat
  dstLamp : (w dstLampPostW).toNat = (w dstLampPreW).toNat + (w lampInW).toNat
  srcLive : (w srcLampPostW).toNat = (w srcLiveW).toNat + (w tokOneW).toNat
  dstLive : (w dstLampPreW).toNat = (w dstLiveW).toNat + (w tokOneW).toNat

private theorem moves_iff {w : Nat → Word} (M : Masks w) (N : Modes w) : (∀ r ∈ moveRows, r.Sat w) ↔ Moves w := by
  have carries : w mWrapW = (if w kindW = 1#64 then w mNatW else 0#64) →
      Mask ((isSys.xor (wd mWrapW)).eval w) (Carries w) := by
    intro e
    have wr := mask_pick N.nat e
    have sy := M.sys
    rw [WordLin.eval_xor, wd, WordLin.eval_word]
    rcases wr with ⟨p, e⟩ | ⟨p, e⟩ <;> rcases sy with ⟨q, d⟩ | ⟨q, d⟩ <;> rw [e, d]
    · exact absurd (q.symm.trans p.1) (by decide)
    · exact .inl ⟨.inr p, by decide⟩
    · exact .inl ⟨.inl q, by decide⟩
    · exact .inr ⟨fun n => n.elim q p, by decide⟩
  have carryPick : ∀ a o, w mWrapW = (if w kindW = 1#64 then w mNatW else 0#64) →
      ((pick (isSys.xor (wd mWrapW)) (wd a) o).Sat w ↔ w o = if Carries w then w a else 0#64) := by
    intro a o e; rw [pick_iff (carries e), wd, WordLin.eval_word]
  simp only [moveRows, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, pick_iff (mask_no N.self), pick_iff (mask_word M.tok), pick_iff (mask_word M.close),
    pick_iff M.sys, pick_iff (mask_word N.alt), pick_iff (mask_word M.fee), WordAndRow.sat_eqLin_iff, addRows_iff]
  simp only [wd, WordLin.eval_word, WordLin.eval_xor] at carryPick ⊢
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩, u1⟩, u2⟩
    exact ⟨⟨a, b, c, d, e, f, g, h, i, j, k, l, (carryPick _ _ l).1 m, n, o, p, (carryPick _ _ l).1 q, r, s⟩,
      t1, t2, t3, t4, t5, t6, t7, t8, t9, u1, u2⟩
  · rintro ⟨⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s⟩, t1, t2, t3, t4, t5, t6, t7, t8, t9, u1, u2⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b, c, d, e, f, g, h, i, j, k, l, (carryPick _ _ l).2 m, n, o, p, (carryPick _ _ l).2 q, r, s⟩,
      t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩, u1⟩, u2⟩

/-- The circuit is these six groups. -/
private theorem step_iff {w : Nat → Word} : partialConservationStep.Sat w ↔
    Masks w ∧ Modes w ∧ Keys w ∧ Rules w ∧ Fees w ∧ Moves w := by
  rw [WordCircuit.Sat]
  simp only [partialConservationStep, partialConservationRows, List.forall_mem_append]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨c, k⟩, m⟩, y⟩, r⟩, f⟩, v⟩, u⟩
    have M := masks_iff.1 ⟨c, k⟩
    have N := (modes_iff M).1 m
    exact ⟨M, N, (keys_iff N).1 y, (rules_iff M N).1 r, fees_iff.1 ⟨f, u⟩, (moves_iff M N).1 v⟩
  · rintro ⟨M, N, y, r, f, v⟩
    have ck := masks_iff.2 M
    have fu := fees_iff.2 f
    exact ⟨⟨⟨⟨⟨⟨⟨ck.1, ck.2⟩, (modes_iff M).2 N⟩, (keys_iff N).2 y⟩, (rules_iff M N).2 r⟩, fu.1⟩, (moves_iff M N).2 v⟩, fu.2⟩

/-! ## Soundness -/

private theorem toNat_pick {P : Prop} [Decidable P] {x : Word} : (if P then x else 0#64).toNat = if P then x.toNat else 0 := by
  split <;> rfl

private theorem moved_eq {w : Nat → Word} {a m : Nat} (e : w m = if ¬w selfW = 1#64 then w a else 0#64) :
    (w m).toNat = moved w (w a).toNat := by
  rw [e, toNat_pick, moved]
  if s : w selfW = 1#64 then simp [s] else simp [s]

/-- The rate's arithmetic: with `x + r = 10,000 q` and `r` under `10,000`, `q` is `x / 10,000` rounded up. -/
private theorem Fees.fee {w : Nat → Word} (M : Masks w) (F : Fees w) :
    (w feeW).toNat = transferFee (w amountW).toNat (w bpsW).toNat (w maxFeeW).toNat := by
  have h1 := F.sum; have h2 := F.high; have h3 := F.small; have h4 := F.product; have h5 := F.whole
  rw [M.nineK] at h3
  rw [M.tenK] at h5
  have n : (9999#64).toNat = 9999 := rfl
  have t : (10000#64).toNat = 10000 := rfl
  rw [n] at h3; rw [t] at h5
  unfold transferFee
  generalize (w amountW).toNat * (w bpsW).toNat = x at h4 ⊢
  have q : (w qW).toNat = (x + 9999) / 10000 := by omega
  rw [← q]
  have s := F.slack
  rcases F.least with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> rw [a, b] at s <;> rw [a] <;> omega

private theorem lampOut_eq {w : Nat → Word} (V : Picks w) : (w lampOutW).toNat = lampOut w := by
  have m := moved_eq V.mAmt
  rw [V.lampOut, V.lampA, V.lampB, V.lampC, PartialConservation.lampOut, ← m]
  if a : Carries w then
    have n2 : ¬w kindW = 2#64 := by rcases a with a | ⟨a, -⟩ <;> rw [a] <;> decide
    have n4 : ¬w kindW = 4#64 := by rcases a with a | ⟨a, -⟩ <;> rw [a] <;> decide
    rw [ite_eq_left a, ite_eq_right n2, ite_eq_right n4, ite_eq_left a]; simp
  else
    rw [ite_eq_right a, ite_eq_right (c := _ ∨ _) a]
    if b : w kindW = 2#64 then
      have n4 : ¬w kindW = 4#64 := by rw [b]; decide
      rw [ite_eq_left b, ite_eq_right n4, ite_eq_left b]; simp
    else
      rw [ite_eq_right b, ite_eq_right b]
      split <;> simp

private theorem lampIn_eq {w : Nat → Word} (V : Picks w) : (w lampInW).toNat = lampIn w := by
  have m := moved_eq V.mNet
  rw [V.lampIn, V.lampD, V.lampB, PartialConservation.lampIn, ← m]
  if a : Carries w then
    have n2 : ¬w kindW = 2#64 := by rcases a with a | ⟨a, -⟩ <;> rw [a] <;> decide
    rw [ite_eq_left a, ite_eq_right n2, ite_eq_left a]; simp
  else
    rw [ite_eq_right a, ite_eq_right (c := _ ∨ _) a]
    split <;> simp

private theorem balOut_eq {w : Nat → Word} (V : Picks w) : (w balOutW).toNat = balOut w := by
  have m := moved_eq V.mAmt
  rw [V.balOut, V.tokOut, V.closeBal, PartialConservation.balOut, ← m]
  if a : w kindW = 1#64 then
    have n2 : ¬w kindW = 2#64 := by rw [a]; decide
    rw [ite_eq_left a, ite_eq_right n2, ite_eq_left a]; simp
  else
    rw [ite_eq_right a, ite_eq_right a]
    split <;> simp

private theorem balIn_eq {w : Nat → Word} (V : Picks w) : (w balInW).toNat = balIn w := by
  rw [V.balIn, toNat_pick, PartialConservation.balIn, moved_eq V.mNet]

private theorem not_one {x : Word} (h : x = 0#64) : ¬x = 1#64 := by rw [h]; decide

/-- **Soundness**: a trace that satisfies the circuit is a step. -/
theorem partialConservationRows_sound {w : Nat → Word} (h : partialConservationStep.Sat w) : Step w := by
  obtain ⟨M, N, K, R, F, V⟩ := step_iff.1 h
  have bit0 : ∀ {x : Word}, Bit x → ¬x = 1#64 → x = 0#64 := fun b n => b.resolve_right n
  exact {
    kind := M.kind
    bits := N.bits
    modes := ⟨N.t22K, N.chkK, N.altK, fun n => ⟨N.natK n, bit0 N.bits.1 (N.natS n)⟩⟩
    self := K.self_iff M N
    selfKinds := ⟨fun c => bit0 N.bits.2.2.2.2 (N.closeS c), N.aloneS⟩
    selfPre := fun s => ⟨K.lamp s, K.bal s⟩
    program := by
      refine ⟨fun t => ?_, R.progSys, R.progDst⟩
      split
      · next e => exact R.prog22 e
      · next e => exact R.progSpl ⟨t, e⟩
    authority := ⟨R.authSrc, fun t a => R.authOwner ⟨t, not_one a⟩, fun a => ⟨R.altTag a, R.authAlt a⟩⟩
    closeAuthority := R.closeTag
    states := ⟨R.srcState, R.dstState⟩
    mint := fun t => ⟨R.mintSrc t, R.mintDst t, R.hook t⟩
    decimals := R.decimals
    fee := F.fee M
    rate := by
      refine ⟨?_, fun z => R.bps (not_one z)⟩
      have r := F.rate
      rw [M.tenK] at r
      have t : (10000#64).toNat = 10000 := rfl
      omega
    split := F.split.symm
    plain := R.dataLen
    budgetTag := by
      have lo := R.tagLow; have hi := R.tagHigh
      rw [M.four] at hi
      have t : (4#64).toNat = 4 := rfl
      refine ⟨by omega, fun k => ?_⟩
      rw [R.budOne, ite_eq_left k, M.one] at lo
      have o : (1#64).toNat = 1 := rfl
      omega
    unmoved := R.amount
    closeEmpty := fun c => ⟨R.withheld c, fun n => R.empty ⟨c, not_one n⟩⟩
    funds := by
      constructor <;> intro k
      · have f := V.tokFunds; rw [V.picks.tokReq, ite_eq_left k] at f; omega
      · have f := V.sysFunds; rw [V.picks.sysReq, ite_eq_left k] at f; omega
    allowance := by
      constructor
      · intro a; have f := V.allowFunds; rw [V.picks.allowReq, ite_eq_left a] at f; omega
      · have p := V.allowPost
        rw [V.picks.allowOut, toNat_pick, moved_eq V.picks.mAmt] at p; exact p.symm
    srcBalance := by rw [← balOut_eq V.picks]; exact V.srcBal.symm
    dstBalance := by rw [← balIn_eq V.picks]; exact V.dstBal.symm
    dstWithheld := by rw [← moved_eq V.picks.mFee]; exact V.dstWithheld.symm
    srcLamports := by rw [← lampOut_eq V.picks]; exact V.srcLamp.symm
    dstLamports := by rw [← lampIn_eq V.picks]; exact V.dstLamp.symm
    live := fun k => by
      have o : (1#64).toNat = 1 := rfl
      have s := V.srcLive; have d := V.dstLive
      rw [V.picks.tokOne, ite_eq_left k, M.one] at s d
      omega }

#assert_std_axioms partialConservationRows_sound

/-! ## Completeness -/

private def maskOf (P : Prop) [Decidable P] : Word := if P then ones else 0#64
private def pickOf (P : Prop) [Decidable P] (x : Word) : Word := if P then x else 0#64

private theorem maskOf_mask (P : Prop) [Decidable P] : Mask (maskOf P) P := by
  unfold maskOf
  if p : P then exact .inl ⟨p, ite_eq_left p⟩ else exact .inr ⟨p, ite_eq_right p⟩

/-- The rate's part of the amount, rounded up. -/
private def feePart (g : Nat → Word) : Nat := ((g amountW).toNat * (g bpsW).toNat + 9999) / 10000

/-- The words of a step from its ports `g`: the ports, then the solved words. -/
def solveTrace (g : Nat → Word) (i : Nat) : Word :=
  if i < 72 then g i else
  let x := (g amountW).toNat * (g bpsW).toNat
  let q := feePart g
  let r := q * 10000 - x
  let max := (g maxFeeW).toNat
  let two := 2 ^ 64
  let differ := ((g 1 ^^^ g 5) ||| (g 2 ^^^ g 6)) ||| ((g 3 ^^^ g 7) ||| (g 4 ^^^ g 8))
  let mv (a : Nat) := pickOf (¬g selfW = 1#64) (g a)
  let carries : Prop := g kindW = 0#64 ∨ (g kindW = 1#64 ∧ g nativeW = 1#64)
  match i with
  | 72 => 1#64
  | 73 => 10000#64
  | 74 => 9999#64
  | 75 => 4#64
  | 76 => maskOf (g kindW = 1#64)
  | 77 => maskOf (g kindW = 2#64)
  | 78 => maskOf (g kindW = 3#64)
  | 79 => maskOf (g kindW = 4#64)
  | 80 => maskOf (g token2022W = 1#64)
  | 81 => maskOf (g checkedW = 1#64)
  | 82 => maskOf (g useAltW = 1#64)
  | 83 => maskOf (g nativeW = 1#64)
  | 84 => maskOf (g selfW = 1#64)
  | 85 => maskOf (max < q)
  | 86 => (g 1 ^^^ g 5) ||| (g 2 ^^^ g 6)
  | 87 => (g 3 ^^^ g 7) ||| (g 4 ^^^ g 8)
  | 88 => differ
  | 89 => differ ||| g selfW
  | 90 => (differ ||| g selfW) - 1#64
  | 91 => BitVec.ofNat 64 (x % two)
  | 92 => BitVec.ofNat 64 (x / two)
  | 93 => BitVec.ofNat 64 q
  | 94 => BitVec.ofNat 64 (q * 10000 % two)
  | 95 => BitVec.ofNat 64 (q * 10000 / two)
  | 96 => BitVec.ofNat 64 r
  | 97 => BitVec.ofNat 64 (9999 - r)
  | 98 => 10000#64 - g bpsW
  | 99 => BitVec.ofNat 64 ((x % two + r) / two)
  | 100 => if max < q then BitVec.ofNat 64 q else g maxFeeW
  | 101 => (if max < q then BitVec.ofNat 64 q else g maxFeeW) - g feeW
  | 102 => mv amountW
  | 103 => mv netW
  | 104 => mv feeW
  | 105 => pickOf (g kindW = 1#64) (mv amountW)
  | 106 => pickOf (g kindW = 2#64) (g srcBalPreW)
  | 107 => pickOf (g kindW = 1#64) (mv amountW) ^^^ pickOf (g kindW = 2#64) (g srcBalPreW)
  | 108 => pickOf (g kindW = 1#64) (mv netW)
  | 109 => pickOf (g kindW = 1#64) (g amountW)
  | 110 => g srcBalPreW - pickOf (g kindW = 1#64) (g amountW)
  | 111 => pickOf (g kindW = 0#64) (g amountW)
  | 112 => g srcLampPreW - pickOf (g kindW = 0#64) (g amountW)
  | 113 => pickOf (g useAltW = 1#64) (g amountW)
  | 114 => g allowPreW - pickOf (g useAltW = 1#64) (g amountW)
  | 115 => pickOf (g useAltW = 1#64) (mv amountW)
  | 116 => pickOf (g kindW = 1#64) (maskOf (g nativeW = 1#64))
  | 117 => pickOf carries (mv amountW)
  | 118 => pickOf (g kindW = 2#64) (g srcLampPreW)
  | 119 => pickOf (g kindW = 4#64) (g amountW)
  | 120 => pickOf carries (mv amountW) ^^^ pickOf (g kindW = 2#64) (g srcLampPreW) ^^^ pickOf (g kindW = 4#64) (g amountW)
  | 121 => pickOf carries (mv netW)
  | 122 => pickOf carries (mv netW) ^^^ pickOf (g kindW = 2#64) (g srcLampPreW)
  | 123 => pickOf (g kindW = 2#64) (ones ^^^ maskOf (g nativeW = 1#64))
  | 124 => pickOf (g kindW = 1#64) 1#64
  | 125 => g srcLampPostW - pickOf (g kindW = 1#64) 1#64
  | 126 => g dstLampPreW - pickOf (g kindW = 1#64) 1#64
  | 127 => pickOf (g kindW = 3#64) 1#64
  | 128 => g budgetTagW - pickOf (g kindW = 3#64) 1#64
  | 129 => 4#64 - g budgetTagW
  | _ => 0#64

/-- A step says the same of the solved trace: it reads the ports alone. -/
private theorem Step.solve {g : Nat → Word} (s : Step g) : Step (solveTrace g) := by
  obtain ⟨a, b, c, d, e, f, h, i, j, k, l, m, n, o, p, q, r, t, u, v, x, y, z, a1, a2, a3, a4⟩ := s
  exact ⟨a, b, c, d, e, f, h, i, j, k, l, m, n, o, p, q, r, t, u, v, x, y, z, a1, a2, a3, a4⟩

private theorem sub_add {a b : Word} (h : b.toNat ≤ a.toNat) : a.toNat = (a - b).toNat + b.toNat := by
  have := a.isLt; have := b.isLt
  rw [BitVec.toNat_sub]; omega

private theorem ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem pickOf_le {P : Prop} [Decidable P] {x a : Word} (h : P → x.toNat ≤ a.toNat) : (pickOf P x).toNat ≤ a.toNat := by
  unfold pickOf
  if p : P then rw [ite_eq_left p]; exact h p else rw [ite_eq_right p]; exact Nat.zero_le _

/-- **Completeness**: from the ports of a step, the solved trace satisfies the circuit. -/
theorem partialConservationRows_complete {g : Nat → Word} (s : Step g) :
    partialConservationStep.Sat (solveTrace g) := by
  have S := s.solve
  have M : Masks (solveTrace g) := ⟨rfl, rfl, rfl, rfl, S.kind, maskOf_mask (g kindW = 1#64),
    maskOf_mask (g kindW = 2#64), maskOf_mask (g kindW = 3#64), maskOf_mask (g kindW = 4#64)⟩
  have N : Modes (solveTrace g) := {
    bits := S.bits
    t22 := maskOf_mask (g token2022W = 1#64)
    chk := maskOf_mask (g checkedW = 1#64)
    alt := maskOf_mask (g useAltW = 1#64)
    nat := maskOf_mask (g nativeW = 1#64)
    self := maskOf_mask (g selfW = 1#64)
    t22K := S.modes.1
    chkK := S.modes.2.1
    altK := S.modes.2.2.1
    natK := fun n => (S.modes.2.2.2 n).1
    natS := fun n => not_one (S.modes.2.2.2 n).2
    closeS := fun c => not_one (S.selfKinds.1 c)
    aloneS := S.selfKinds.2 }
  have differ : g selfW = 1#64 ↔ ((g 1 ^^^ g 5) ||| (g 2 ^^^ g 6)) ||| ((g 3 ^^^ g 7) ||| (g 4 ^^^ g 8)) = 0#64 := by
    rw [s.self, or_zero_iff, or_zero_iff, or_zero_iff]
    simp only [eq_iff_xor, and_assoc]; exact Iff.rfl
  have K : Keys (solveTrace g) := {
    d01 := rfl, d23 := rfl, diff := rfl, nz := rfl
    same := fun e => differ.1 e
    lamp := fun e => (S.selfPre e).1
    bal := fun e => (S.selfPre e).2
    pred := by
      refine sub_add (a := solveTrace g nzW) (b := 1#64) ?_
      change 1 ≤ (_ ||| g selfW : Word).toNat
      refine Nat.pos_of_ne_zero fun z => ?_
      have z := or_zero_iff.1 (BitVec.eq_of_toNat_eq (y := 0#64) z)
      rw [differ.2 z.1] at z
      exact absurd z.2 (by decide) }
  have R : Rules (solveTrace g) := {
    prog22 := fun t => by have p := S.program.1 (S.modes.1 t); rwa [ite_eq_left t] at p
    progSpl := fun ⟨k, t⟩ => by have p := S.program.1 k; rwa [ite_eq_right t] at p
    progSys := S.program.2.1
    progDst := S.program.2.2
    authAlt := fun a => (S.authority.2.2 a).2
    authOwner := fun ⟨k, a⟩ => S.authority.2.1 k (S.bits.2.2.1.resolve_right a)
    authSrc := S.authority.1
    mintSrc := fun k => (S.mint k).1
    mintDst := fun k => (S.mint k).2.1
    altTag := fun a => (S.authority.2.2 a).1
    closeTag := S.closeAuthority
    srcState := S.states.1
    dstState := S.states.2
    decimals := S.decimals
    hook := fun k => (S.mint k).2.2
    bps := fun t => S.rate.2 (S.bits.1.resolve_right t)
    dataLen := S.plain
    amount := S.unmoved
    withheld := fun k => (S.closeEmpty k).1
    empty := fun ⟨k, n⟩ => (S.closeEmpty k).2 (S.bits.2.2.2.1.resolve_right n)
    held := rfl, budOne := rfl
    tagLow := sub_add (pickOf_le fun k => S.budgetTag.2 k)
    tagHigh := (sub_add (a := 4#64) S.budgetTag.1).trans (Nat.add_comm _ _) }
  have F : Fees (solveTrace g) := by
    have bps : (g bpsW).toNat ≤ 10000 := s.rate.1
    have amt := (g amountW).isLt
    have small : (g amountW).toNat * (g bpsW).toNat ≤ (2 ^ 64 - 1) * 10000 := Nat.mul_le_mul (by omega) bps
    have fee : (g feeW).toNat = min (feePart g) (g maxFeeW).toNat := s.fee
    have mx := (g maxFeeW).isLt
    have q : feePart g = ((g amountW).toNat * (g bpsW).toNat + 9999) / 10000 := rfl
    have e1 : solveTrace g pLoW = BitVec.ofNat 64 ((g amountW).toNat * (g bpsW).toNat % 2 ^ 64) := rfl
    have e2 : solveTrace g pHiW = BitVec.ofNat 64 ((g amountW).toNat * (g bpsW).toNat / 2 ^ 64) := rfl
    have e3 : solveTrace g qW = BitVec.ofNat 64 (feePart g) := rfl
    have e4 : solveTrace g qLoW = BitVec.ofNat 64 (feePart g * 10000 % 2 ^ 64) := rfl
    have e5 : solveTrace g qHiW = BitVec.ofNat 64 (feePart g * 10000 / 2 ^ 64) := rfl
    have e6 : solveTrace g rW = BitVec.ofNat 64 (feePart g * 10000 - (g amountW).toNat * (g bpsW).toNat) := rfl
    have e7 : solveTrace g rSlackW = BitVec.ofNat 64 (9999 - (feePart g * 10000 - (g amountW).toNat * (g bpsW).toNat)) := rfl
    have e8 : solveTrace g carryW = BitVec.ofNat 64 (((g amountW).toNat * (g bpsW).toNat % 2 ^ 64 +
      (feePart g * 10000 - (g amountW).toNat * (g bpsW).toNat)) / 2 ^ 64) := rfl
    have ea : solveTrace g amountW = g amountW := rfl
    have eb : solveTrace g bpsW = g bpsW := rfl
    have ten : (solveTrace g tenKW).toNat = 10000 := rfl
    have nine : (solveTrace g nineKW).toNat = 9999 := rfl
    have least : (solveTrace g feeW = solveTrace g maxFeeW ∧ solveTrace g otherW = solveTrace g qW ∧ solveTrace g mCapW = ones) ∨
        (solveTrace g feeW = solveTrace g qW ∧ solveTrace g otherW = solveTrace g maxFeeW ∧ solveTrace g mCapW = 0#64) := by
      have fq : feePart g < 2 ^ 64 := by omega
      if c : (g maxFeeW).toNat < feePart g then
        exact .inl ⟨BitVec.eq_of_toNat_eq (show (g feeW).toNat = (g maxFeeW).toNat by omega),
          ite_eq_left c, ite_eq_left c⟩
      else
        exact .inr ⟨BitVec.eq_of_toNat_eq (show (g feeW).toNat = _ by rw [e3, ofNat_lt fq]; omega),
          ite_eq_right c, ite_eq_right c⟩
    have slack : (solveTrace g otherW).toNat = (solveTrace g feeSlackW).toNat + (solveTrace g feeW).toNat := by
      refine sub_add (a := solveTrace g otherW) (b := g feeW) ?_
      have fq : feePart g < 2 ^ 64 := by omega
      change (g feeW).toNat ≤ (if (g maxFeeW).toNat < feePart g then BitVec.ofNat 64 (feePart g) else g maxFeeW).toNat
      split
      · rw [ofNat_lt fq]; omega
      · omega
    have rate : (solveTrace g tenKW).toNat = (solveTrace g bpsW).toNat + (solveTrace g bpsSlackW).toNat := by
      have := sub_add (a := 10000#64) (b := g bpsW) bps
      change (10000#64).toNat = (g bpsW).toNat + (10000#64 - g bpsW).toNat
      omega
    generalize feePart g = Q at *
    generalize hx : (g amountW).toNat * (g bpsW).toNat = x at *
    refine ⟨?_, ?_, ?_, rate, least, slack, S.split.symm, ?_, ?_⟩
    · rw [e1, e4, e6, e8, ofNat_lt (by omega), ofNat_lt (by omega), ofNat_lt (by omega), ofNat_lt (by omega)]; omega
    · rw [e2, e5, e8, ofNat_lt (by omega), ofNat_lt (by omega), ofNat_lt (by omega)]; omega
    · rw [nine, e6, e7, ofNat_lt (by omega), ofNat_lt (by omega)]; omega
    · rw [ea, eb, hx, e1, e2, ofNat_lt (by omega), ofNat_lt (by omega)]; omega
    · rw [ten, e3, e4, e5, ofNat_lt (by omega), ofNat_lt (by omega), ofNat_lt (by omega)]; omega
  have P : Picks (solveTrace g) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have V : Moves (solveTrace g) := {
    picks := P
    tokFunds := sub_add (pickOf_le fun k => S.funds.1 k)
    sysFunds := sub_add (pickOf_le fun k => S.funds.2 k)
    allowFunds := sub_add (pickOf_le fun a => S.allowance.1 a)
    allowPost := by rw [P.allowOut, toNat_pick, moved_eq P.mAmt]; exact S.allowance.2.symm
    srcBal := by rw [balOut_eq P]; exact S.srcBalance.symm
    dstBal := by rw [balIn_eq P]; exact S.dstBalance.symm
    dstWithheld := by rw [moved_eq P.mFee]; exact S.dstWithheld.symm
    srcLamp := by rw [lampOut_eq P]; exact S.srcLamports.symm
    dstLamp := by rw [lampIn_eq P]; exact S.dstLamports.symm
    srcLive := sub_add (pickOf_le fun k => (S.live k).1)
    dstLive := sub_add (pickOf_le fun k => (S.live k).2) }
  exact step_iff.2 ⟨M, N, K, R, F, V⟩

#assert_std_axioms partialConservationRows_complete

/-! ## Steps that satisfy the circuit -/

/-- The words of a step written as `(first word, values)`. -/
private def ports (l : List (Nat × List Nat)) (i : Nat) : Word :=
  match l.find? fun x => decide (x.1 ≤ i ∧ i < x.1 + x.2.length) with
  | some x => BitVec.ofNat 64 (x.2.getD (i - x.1) 0)
  | none => 0#64

private def t22Words : List Nat := (List.range 4).map fun i => (token2022Word i).toNat
private def splWords : List Nat := (List.range 4).map fun i => (splProgramWord i).toNat

/-- A Token-2022 transfer of 536,489,440 units at a rate of 1 per cent, 5,364,895 withheld. -/
def feeTransfer : Nat → Word := ports
  [(kindW, [1]), (srcKeyW, [1, 1, 1, 1]), (dstKeyW, [2, 2, 2, 2]), (srcProgW, t22Words), (dstProgW, t22Words),
   (authW, [7, 7, 7, 7]), (amountW, [536489440]), (srcLampPreW, [2039280]), (dstLampPreW, [2039280]),
   (srcMintW, [9, 9, 9, 9]), (dstMintW, [9, 9, 9, 9]), (srcOwnerW, [7, 7, 7, 7]), (srcStateW, [1]), (dstStateW, [1]),
   (srcBalPreW, [4892238600]), (dstBalPreW, [30579640408]), (mintKeyW, [9, 9, 9, 9]), (mintDecW, [6]), (ixDecW, [6]),
   (bpsW, [100]), (maxFeeW, [1000000000]), (token2022W, [1]), (checkedW, [1]),
   (netW, [531124545]), (feeW, [5364895]), (srcLampPostW, [2039280]), (dstLampPostW, [2039280]),
   (srcBalPostW, [4355749160]), (dstBalPostW, [31110764953]), (dstWithheldPostW, [5364895])]

/-- A System transfer of everything the source holds. -/
def systemTransfer : Nat → Word := ports
  [(srcKeyW, [1, 1, 1, 1]), (dstKeyW, [2, 2, 2, 2]), (authW, [1, 1, 1, 1]), (amountW, [890880]),
   (srcLampPreW, [890880]), (dstLampPreW, [5]), (netW, [890880]), (dstLampPostW, [890885])]

/-- A wrapped SOL account closed by its owner: its lamports go, and its 40 tokens with them. -/
def nativeClose : Nat → Word := ports
  [(kindW, [2]), (srcKeyW, [1, 1, 1, 1]), (dstKeyW, [2, 2, 2, 2]), (srcProgW, splWords), (authW, [7, 7, 7, 7]),
   (srcLampPreW, [2039320]), (dstLampPreW, [5]), (srcMintW, [9, 9, 9, 9]), (srcOwnerW, [7, 7, 7, 7]), (srcStateW, [1]),
   (srcBalPreW, [40]), (nativeW, [1]), (dstLampPostW, [2039325])]

/-- A compute budget instruction, and a fee of 5,000 lamports. -/
def budgetStep : Nat → Word := ports [(kindW, [3]), (selfW, [1]), (budgetTagW, [2])]
def feeStep : Nat → Word := ports
  [(kindW, [4]), (srcKeyW, [1, 1, 1, 1]), (dstKeyW, [1, 1, 1, 1]), (authW, [1, 1, 1, 1]), (amountW, [5000]),
   (srcLampPreW, [7000]), (dstLampPreW, [7000]), (selfW, [1]), (netW, [5000]), (srcLampPostW, [2000]), (dstLampPostW, [7000])]

-- Every kind has a step, so `Step` asks nothing no instruction meets.
example : Step feeTransfer := by constructor <;> decide
example : Step systemTransfer := by constructor <;> decide
example : Step nativeClose := by constructor <;> decide
example : Step budgetStep := by constructor <;> decide
example : Step feeStep := by constructor <;> decide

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

def srcKeyOf (w : Nat → Word) : Key := [w (srcKeyW + 0), w (srcKeyW + 1), w (srcKeyW + 2), w (srcKeyW + 3)]
def dstKeyOf (w : Nat → Word) : Key := [w (dstKeyW + 0), w (dstKeyW + 1), w (dstKeyW + 2), w (dstKeyW + 3)]

/-- The step's pre words are the accounts' state. A compute budget step names no account. -/
structure Reads (σ : Key → Acct) (w : Nat → Word) : Prop where
  srcLamports : w kindW ≠ 3#64 → (w srcLampPreW).toNat = (σ (srcKeyOf w)).lamports
  dstLamports : w kindW ≠ 3#64 → (w dstLampPreW).toNat = (σ (dstKeyOf w)).lamports
  srcBalance : w kindW = 1#64 ∨ w kindW = 2#64 → (w srcBalPreW).toNat = (σ (srcKeyOf w)).balance
  dstBalance : w kindW = 1#64 → (w dstBalPreW).toNat = (σ (dstKeyOf w)).balance
  dstWithheld : w kindW = 1#64 → (w dstWithheldPreW).toNat = (σ (dstKeyOf w)).withheld

/-- The accounts after the step: the source and the destination at the words the kind writes. -/
def after (σ : Key → Acct) (w : Nat → Word) (k : Key) : Acct :=
  if w kindW = 3#64 then σ k
  else if k = srcKeyOf w then
    ⟨if w kindW = 1#64 ∨ w kindW = 2#64 then (w srcBalPostW).toNat else (σ k).balance, (σ k).withheld,
     (w srcLampPostW).toNat⟩
  else if k = dstKeyOf w then
    ⟨if w kindW = 1#64 then (w dstBalPostW).toNat else (σ k).balance,
     if w kindW = 1#64 then (w dstWithheldPostW).toNat else (σ k).withheld, (w dstLampPostW).toNat⟩
  else σ k

/-- The steps `ws` lead the accounts from `σ` to `σ'`, each satisfying the circuit. -/
def Runs : (Key → Acct) → List (Nat → Word) → (Key → Acct) → Prop
  | σ, [], σ' => σ' = σ
  | σ, w :: ws, σ' => Reads σ w ∧ partialConservationStep.Sat w ∧ Runs (after σ w) ws σ'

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

/-- The tokens held and withheld over the accounts `K`, and their lamports. -/
def tokens (K : List Key) (σ : Key → Acct) : Nat := (K.map fun k => (σ k).balance + (σ k).withheld).sum
def lamports (K : List Key) (σ : Key → Acct) : Nat := (K.map fun k => (σ k).lamports).sum

/-- The fee a step takes from an account of `K`. -/
def feePaid (K : List Key) (w : Nat → Word) : Nat :=
  if w kindW = 4#64 ∧ srcKeyOf w ∈ K then (w amountW).toNat else 0
/-- The tokens of an account of `K` the step closes. -/
def unwrapped (K : List Key) (w : Nat → Word) : Nat :=
  if w kindW = 2#64 ∧ srcKeyOf w ∈ K then (w srcBalPreW).toNat else 0

private theorem step_conserves {σ : Key → Acct} {w : Nat → Word} (rd : Reads σ w)
    (h : partialConservationStep.Sat w) {K : List Key} (nd : K.Nodup)
    (both : w kindW ≠ 3#64 → (srcKeyOf w ∈ K ↔ dstKeyOf w ∈ K)) :
    tokens K (after σ w) + unwrapped K w = tokens K σ ∧ lamports K (after σ w) + feePaid K w = lamports K σ := by
  have S := partialConservationRows_sound h
  if k3 : w kindW = 3#64 then
    have same : after σ w = σ := funext fun k => by simp [after, k3]
    have n2 : ¬(w kindW = 2#64 ∧ srcKeyOf w ∈ K) := fun n => absurd (k3.symm.trans n.1) (by decide)
    have n4 : ¬(w kindW = 4#64 ∧ srcKeyOf w ∈ K) := fun n => absurd (k3.symm.trans n.1) (by decide)
    rw [same, unwrapped, feePaid, ite_eq_right n2, ite_eq_right n4]; exact ⟨rfl, rfl⟩
  else
  have both := both k3
  have keys : srcKeyOf w = dstKeyOf w ↔ w selfW = 1#64 := by
    rw [S.self]; simp [srcKeyOf, dstKeyOf, Same4, Is4]
  if hs : srcKeyOf w ∈ K then
    have hd := both.1 hs
    have r1 := rd.srcLamports k3; have r2 := rd.dstLamports k3
    have p1 := S.srcLamports; have p2 := S.dstLamports; have p3 := S.srcBalance; have p4 := S.dstBalance
    have p5 := S.dstWithheld; have sp := S.split
    have at_s : after σ w (srcKeyOf w) =
        ⟨if w kindW = 1#64 ∨ w kindW = 2#64 then (w srcBalPostW).toNat else (σ (srcKeyOf w)).balance,
         (σ (srcKeyOf w)).withheld, (w srcLampPostW).toNat⟩ := by simp [after, k3]
    if e : w selfW = 1#64 then
      have ke := keys.2 e
      have off : ∀ k, k ≠ srcKeyOf w → after σ w k = σ k := fun k h1 => by
        simp [after, k3, h1, show k ≠ dstKeyOf w from ke ▸ h1]
      have t := sum_one (f := fun k => (σ k).balance + (σ k).withheld)
        (g := fun k => (after σ w k).balance + (after σ w k).withheld) nd hs fun k h1 => by simp only [off k h1]
      have l := sum_one (f := fun k => (σ k).lamports) (g := fun k => (after σ w k).lamports) nd hs
        fun k h1 => by simp only [off k h1]
      simp only [at_s] at t l
      have n2 : w kindW ≠ 2#64 := fun c => absurd (e.symm.trans (S.selfKinds.1 c)) (by decide)
      simp only [lampOut, lampIn, balOut, balIn, moved, e, n2, ite_true, ite_false, ite_self, or_false] at p1 p2 p3 p4 p5 t
      simp only [tokens, lamports, unwrapped, feePaid, n2, hs, and_true, ite_false]
      rcases S.kind with k | k | k | k | k
      · simp [k] at p1 t ⊢; constructor <;> omega
      · have r3 := rd.srcBalance (.inl k)
        simp [k] at p1 p3 t ⊢; constructor <;> omega
      · exact absurd k n2
      · exact absurd k k3
      · simp [k] at p1 t ⊢; constructor <;> omega
    else
      have ke : srcKeyOf w ≠ dstKeyOf w := fun h => e (keys.1 h)
      have off : ∀ k, k ≠ srcKeyOf w → k ≠ dstKeyOf w → after σ w k = σ k := fun k h1 h2 => by
        simp [after, h1, h2]
      have at_d : after σ w (dstKeyOf w) =
          ⟨if w kindW = 1#64 then (w dstBalPostW).toNat else (σ (dstKeyOf w)).balance,
           if w kindW = 1#64 then (w dstWithheldPostW).toNat else (σ (dstKeyOf w)).withheld,
           (w dstLampPostW).toNat⟩ := by simp [after, k3, Ne.symm ke]
      have t := sum_two (f := fun k => (σ k).balance + (σ k).withheld)
        (g := fun k => (after σ w k).balance + (after σ w k).withheld) nd hs hd ke
        fun k h1 h2 => by simp only [off k h1 h2]
      have l := sum_two (f := fun k => (σ k).lamports) (g := fun k => (after σ w k).lamports) nd hs hd ke
        fun k h1 h2 => by simp only [off k h1 h2]
      simp only [at_s, at_d] at t l
      simp only [lampOut, lampIn, balOut, balIn, moved, e, ite_false] at p1 p2 p3 p4 p5
      simp only [tokens, lamports, unwrapped, feePaid, hs, and_true]
      rcases S.kind with k | k | k | k | k
      · have z : (w feeW).toNat = 0 := by
          have b : w bpsW = 0#64 := S.rate.2 (S.bits.1.resolve_right fun o => by
            rcases S.modes.1 o with c | c <;> exact absurd (k.symm.trans c) (by decide))
          rw [S.fee, b]; simp [transferFee]
        simp [k] at p1 p2 t ⊢; constructor <;> omega
      · have r3 := rd.srcBalance (.inl k); have r4 := rd.dstBalance k; have r5 := rd.dstWithheld k
        if n : w nativeW = 1#64 then
          have z : (w feeW).toNat = 0 := by
            rw [S.fee, S.rate.2 (S.modes.2.2.2 n).2]; simp [transferFee]
          simp [k, n] at p1 p2 p3 p4 t ⊢; constructor <;> omega
        else simp [k, n] at p1 p2 p3 p4 t ⊢; constructor <;> omega
      · have r3 := rd.srcBalance (.inr k)
        simp [k] at p1 p2 p3 t ⊢; constructor <;> omega
      · exact absurd k k3
      · exact absurd (S.selfKinds.2 (.inr k)) e
  else
    have hd : dstKeyOf w ∉ K := fun h => hs (both.2 h)
    have same : ∀ k ∈ K, after σ w k = σ k := fun k hk => by
      simp [after, show k ≠ srcKeyOf w from fun h => hs (h ▸ hk), show k ≠ dstKeyOf w from fun h => hd (h ▸ hk)]
    simp only [tokens, lamports, unwrapped, feePaid, hs, and_false, ite_false, Nat.add_zero]
    constructor <;> congr 1 <;> exact List.map_congr_left fun k hk => by rw [same k hk]

/-- **Conservation over steps**: when the steps `ws` lead the accounts from `σ` to `σ'`, then over
distinct accounts `K` the lamports before are those after and the fees `K`'s payers paid, and the
tokens held and withheld before are those after and the wrapped SOL in the accounts of `K` that were
closed, if every step has both its accounts in `K` or neither: `K` all the opened accounts, or for
the tokens those of one mint (`Step.mint`). -/
theorem runs_conserve {K : List Key} (nd : K.Nodup) : ∀ {ws : List (Nat → Word)} {σ σ' : Key → Acct},
    Runs σ ws σ' → (∀ w ∈ ws, w kindW ≠ 3#64 → (srcKeyOf w ∈ K ↔ dstKeyOf w ∈ K)) →
    tokens K σ' + (ws.map (unwrapped K)).sum = tokens K σ ∧
    lamports K σ' + (ws.map (feePaid K)).sum = lamports K σ
  | [], _, _, e, _ => by cases e; exact ⟨rfl, rfl⟩
  | w :: _, _, _, ⟨rd, h, rest⟩, both => by
    have one := step_conserves rd h nd (both w (List.mem_cons_self ..))
    have more := runs_conserve nd rest fun w' hw' => both w' (List.mem_cons_of_mem _ hw')
    simp only [List.map_cons, List.sum_cons]
    omega

#assert_std_axioms runs_conserve

#guard partialConservationRows.length = 150
#guard partialConservationStep.numWords = 130

end PartialConservation
end SolanaLift
