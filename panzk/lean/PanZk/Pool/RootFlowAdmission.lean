-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BlindCombinatorialClearing
import Dsig.Tooth

/-! Owner-proved admission of a funded packed root-system combinatorial order.

The circuit exposes a compact 4-word (`32`-byte) `pubIo` TurboSHAKE256 commitment to the entire
public statement (`venue`, `cash`, `cashEscrowCm`, `cap`, up to `8` per-good asset IDs, escrow
commitments, and active masks, slot ceilings, marginal cash outlays, per-good source-slot
bitmasks, and the verifier-expanded Hint-MLWE NTT matrices and targets), hashed inside a
`SlabHashBank`.

The theorem `circuit_sound` covers the following obligations.
1. Compact 4-word `pubIo` binding to all `346,741` statement words via `SlabHashBank`;
2. Every slot quantity `qty[j] ≤ bounds[j]`, `0 < volume ≤ cap`, and exact cash outlay
   `cost ≤ cashAmount` with no 64-bit overflow. Cash cost is positive exactly when some
   occupied slot has positive marginal outlay;
3. For every good `g < 8`, exact source-good supply `goodNeed g = ∑_{j ∈ source(g)} qty[j]` is
   zero on inactive goods, bounded by `goodAmount[g]`, and bound to an authenticated `DRGPN5`
   escrow note commitment `goodCm[g]` whenever good `g` is active (closing uncollateralized sell
   and zero-limit spread spoofing);
4. All escrow tags equal the hash of the venue, the computed schedule digest and zero.

The circuit also checks the noise bounds and both NTT prime limbs using `Dealer.residue` and
`Dealer.transform`. The theorem does not establish the semantics of those additional checks. -/
namespace PanZk.Pool.RootFlowAdmission

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabHashBank (allocBank bankBlock_slot slot NoPub withBank)
open Dsig.Compiler.SlabCall (Circuit)
open PanZk.Zkvm.BlindCombinatorialClearing (Shape)
open PanZk.Zkvm.BlindCombinatorialClearing.Dealer
  (literal literal_sound literal_pubIoRev
   residue residue_sound residue_pubIoRev
   transform transform_pubIoRev
   mulNoOverflowW mulNoOverflowW_sound mulNoOverflowW_pubIoRev
   subNoUnderflowW subNoUnderflowW_sound subNoUnderflowW_pubIoRev
   andW andW_sound andW_pubIoRev
   rank forN forN_pubIoRev addTerm addTerm_pubIoRev
   spongeBlockCount turboShakeWordsSpec turboShakeWordsW turboShakeWordsW_sound
   turboShakeWordsW_pubIoRev eval_srl_nat)
open PanZk.Pool.FlowCurve (q0 q1 psi0 psi1 flowDelta zetaAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- Maximum number of distinct non-cash goods supported in a root-system combinatorial book. -/
def maxRootGoods : Nat := 8

-- Keep the kernel from reducing the whole accumulator while rewriting its laws.
opaque checkedSlots : { n : Nat // n = 256 } := ⟨256, rfl⟩
def totalSlots := checkedSlots.val
theorem totalSlots_eq : totalSlots = 256 := checkedSlots.property

def goodAssetsOff : Nat := 13
def goodCmsOff : Nat := goodAssetsOff + 4 * maxRootGoods
def goodActiveOff : Nat := goodCmsOff + 4 * maxRootGoods
def boundsOff : Nat := goodActiveOff + maxRootGoods
def outlayOff : Nat := boundsOff + 256
def sourceBitsOff : Nat := outlayOff + 256
def paramsOff : Nat := sourceBitsOff + 4 * maxRootGoods
def limbPolys : Nat := (rank + 1) * (rank + 1)
def smallPolys : Nat := 2 * rank + 1
def admitStmtWords : Nat := paramsOff + 2 * limbPolys * 256

/-- Domain prefix `"ssq/root-admit/stmt/v2\0\0"` (24 bytes = 3 little-endian 64-bit words). -/
def admitStmtPrefix : Array (BitVec 64) :=
  #[0x746f6f722f717373#64, 0x732f74696d64612d#64, 0x000032762f746d74#64]

def admitBankBlocks : Nat := spongeBlockCount (admitStmtPrefix.size + admitStmtWords)

/-- Exact word index where `RootFlowAdmission`'s `SlabHashBank` begins. -/
def admitBankBase : Nat :=
  4 + admitStmtWords + 256 + smallPolys * 256 + 1 + 4 + 3 + maxRootGoods + 4 * maxRootGoods + 3 * maxRootGoods

/-- Slice `n` wires starting at `off` from an `Array WWord` as a `WVec n`. -/
def subVec (arr : Array WWord) (off n : Nat) : WVec n :=
  ⟨(List.range n).map fun k => arr[off + k]!, by simp⟩

@[simp] theorem subVec_vals (w : Nat → BitVec 64) (arr : Array WWord) (off n : Nat) :
    (subVec arr off n).vals w = (List.range n).map fun k => arr[off + k]!.val w := by
  simp [subVec, WVec.vals, List.map_map, Function.comp_def]

/-- Expand a 1-bit wire `bit ∈ {0, 1}` into a full 64-bit mask `{0, 0xFFFFFFFFFFFFFFFF}` in
    one `carryRow` (`runOkFast`-schedulable as `Def.carry`). -/
def bitMaskW (bit : WWord) : SlabM WWord := do
  let c ← allocPrivWord
  emitRow (carryRow bit.lin (.const 0xFFFFFFFFFFFFFFFF#64) SlabLin.zero c.idx)
  return c

@[simp] theorem bitMaskW_pubIoRev (bit : WWord) (s : SlabSt) :
    ((bitMaskW bit).run s).2.pubIoRev = s.pubIoRev := by
  simp [bitMaskW]

theorem bitMaskW_sound (w : Nat → BitVec 64) (bit : WWord)
    (hbit : bit.val w = 0#64 ∨ bit.val w = 1#64) :
    SlabSound w (bitMaskW bit)
      (fun mask => mask.val w = if bit.val w = 1#64 then 0xFFFFFFFFFFFFFFFF#64 else 0#64) := by
  unfold bitMaskW
  apply (allocPrivWord_sound w).step; intro c _
  apply (emitRow_sound w _).step; intro _ hrow
  refine SlabSound.pure w c ?_
  have hci : ∀ i, 0 < i → (0#64 : BitVec 64).getLsbD i = false := fun i _ => by simp
  have hrow' : ((bit.val w ^^^ ((c.val w <<< 1) ^^^ 0#64)) &&&
      (0xFFFFFFFFFFFFFFFF#64 ^^^ ((c.val w <<< 1) ^^^ 0#64))) ^^^
      (c.val w ^^^ ((c.val w <<< 1) ^^^ 0#64)) = 0#64 := by
    simpa only [carryRow, SlabAndRow.Sat, eval_xor, eval_sl1, eval_const, eval_word, eval_zero, WWord.eval_lin, WWord.val] using hrow
  have hbits := carry_bits hci hrow'
  rcases hbit with h0 | h1
  · rw [h0] at hbits ⊢
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ite_false]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hbits i hi]
    simp only [BitVec.getLsbD_zero]
    have hcarry0 : ∀ k : Fin 64, BitVec.carry (k.val + 1) 0#64 0xFFFFFFFFFFFFFFFF#64 false = false := by
      decide
    exact hcarry0 ⟨i, hi⟩
  · rw [h1] at hbits ⊢
    simp only [ite_true]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hbits i hi]
    have hcarry1 : ∀ k : Fin 64, BitVec.carry (k.val + 1) 1#64 0xFFFFFFFFFFFFFFFF#64 false = true := by
      decide
    have hall : ∀ k : Fin 64, (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD k.val = true := by
      decide
    exact (hcarry1 ⟨i, hi⟩).trans (hall ⟨i, hi⟩).symm

/-- Check every slot bound `qty[j] ≤ stmt[boundsOff + j]`, accumulating total `volume` and total
    cash `cost = ∑ qty[j] * stmt[outlayOff + j]` without 64-bit overflow. -/
def slotBoundsAndOutlayW (qty stmt : Array WWord) (zero : WWord) : Nat → SlabM (WWord × WWord)
  | 0 => pure (zero, zero)
  | n + 1 => do
    let (volume, cost) ← slotBoundsAndOutlayW qty stmt zero n
    assertLeW qty[n]! stmt[boundsOff + n]!
    let volume' ← addNoOverflowW volume qty[n]!
    let outlay ← mulNoOverflowW qty[n]! stmt[outlayOff + n]!
    let cost' ← addNoOverflowW cost outlay
    return (volume', cost')

@[simp] theorem slotBoundsAndOutlayW_pubIoRev (qty stmt : Array WWord) (zero : WWord) (n : Nat)
    (s : SlabSt) : ((slotBoundsAndOutlayW qty stmt zero n).run s).2.pubIoRev = s.pubIoRev := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [slotBoundsAndOutlayW, SlabM.run_bind, SlabM.run_pure, assertLeW_pubIoRev,
      addNoOverflowW_pubIoRev, mulNoOverflowW_pubIoRev, ih]

theorem slotBoundsAndOutlayW_sound (w : Nat → BitVec 64) (qty stmt : Array WWord) (zero : WWord)
    (hz : zero.val w = 0#64) :
    ∀ n, SlabSound w (slotBoundsAndOutlayW qty stmt zero n)
      (fun res =>
        (∀ j < n, (qty[j]!.val w).toNat ≤ (stmt[boundsOff + j]!.val w).toNat) ∧
        (res.1.val w).toNat = ((List.range n).map fun j => (qty[j]!.val w).toNat).sum ∧
        (res.2.val w).toNat =
          ((List.range n).map fun j =>
            (qty[j]!.val w).toNat * (stmt[outlayOff + j]!.val w).toNat).sum)
  | 0 => SlabSound.pure w (zero, zero) (by simp [hz])
  | n + 1 => by
    unfold slotBoundsAndOutlayW
    apply (slotBoundsAndOutlayW_sound w qty stmt zero hz n).step; intro ⟨vol, cost⟩ ⟨hb, hvol, hcost⟩
    apply (assertLeW_sound w qty[n]! stmt[boundsOff + n]!).step; intro _ hle
    apply (addNoOverflowW_sound w vol qty[n]!).step; intro vol' hvol'
    apply (mulNoOverflowW_sound w qty[n]! stmt[outlayOff + n]!).step; intro out hout
    apply (addNoOverflowW_sound w cost out).step; intro cost' hcost'
    dsimp only at hvol hcost
    refine SlabSound.pure w (vol', cost') ⟨?_, ?_, ?_⟩
    · intro j hj
      by_cases hjn : j = n
      · subst hjn; exact hle
      · exact hb j (by omega)
    · dsimp only
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      omega
    · dsimp only
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      omega

/-- Extract whether slot `j` has good `g` as its source from the 256-bit source bitmask. -/
def slotIsSource (w : Nat → BitVec 64) (stmt : Array WWord) (g j : Nat) : Bool :=
  (stmt[sourceBitsOff + g * 4 + j / 64]!.val w).getLsbD (j % 64)

private theorem srl_and_one (v : BitVec 64) (k : Nat) (_hk : k < 64) :
    ((v >>> k) &&& 1#64) = if v.getLsbD k then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases hi0 : i = 0
  · subst hi0
    simp
    cases v.getLsbD k <;> rfl
  · have h1 : (1#64 : BitVec 64).getLsbD i = false := by
      have hall : ∀ m : Fin 64, 0 < m.val → (1#64 : BitVec 64).getLsbD m.val = false := by decide
      exact hall ⟨i, hi⟩ (show 0 < i by omega)
    rw [h1, Bool.and_false]
    cases v.getLsbD k
    · simp
    · simpa using h1.symm

/-- Accumulate total offered lots of source good `g` across slots `0..n-1` without overflow. -/
def sourceGoodAccumW (qty stmt : Array WWord) (zero : WWord) (g : Nat) : Nat → SlabM WWord
  | 0 => pure zero
  | n + 1 => do
    let goodNeed ← sourceGoodAccumW qty stmt zero g n
    let bit ← andW (stmt[sourceBitsOff + g * 4 + n / 64]!.shift (.srl (UInt8.ofNat (n % 64)))) (.const 1#64)
    let mask ← bitMaskW bit
    let contrib ← andW qty[n]!.lin mask.lin
    addNoOverflowW goodNeed contrib

@[simp] theorem sourceGoodAccumW_pubIoRev (qty stmt : Array WWord) (zero : WWord) (g n : Nat)
    (s : SlabSt) : ((sourceGoodAccumW qty stmt zero g n).run s).2.pubIoRev = s.pubIoRev := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [sourceGoodAccumW, SlabM.run_bind, andW_pubIoRev, bitMaskW_pubIoRev,
      addNoOverflowW_pubIoRev, ih]

theorem sourceGoodAccumW_sound (w : Nat → BitVec 64) (qty stmt : Array WWord) (zero : WWord)
    (hz : zero.val w = 0#64) (g : Nat) :
    ∀ n, SlabSound w (sourceGoodAccumW qty stmt zero g n)
      (fun goodNeed =>
        (goodNeed.val w).toNat =
          ((List.range n).map fun j =>
            if slotIsSource w stmt g j then (qty[j]!.val w).toNat else 0).sum)
  | 0 => SlabSound.pure w zero (by simp [hz])
  | n + 1 => by
    unfold sourceGoodAccumW
    apply (sourceGoodAccumW_sound w qty stmt zero hz g n).step; intro acc hacc
    apply (andW_sound w _ _).step; intro bit hbit
    have hshift : (UInt8.ofNat (n % 64)).toNat = n % 64 := by
      have : n % 64 < 64 := Nat.mod_lt _ (by decide)
      simp; omega
    have hbitVal : bit.val w = if slotIsSource w stmt g n then 1#64 else 0#64 := by
      rw [hbit, WWord.eval_shift, eval_const, eval_srl_nat, hshift,
        ite_eq_right (by have := Nat.mod_lt n (by decide : 0 < 64); omega)]
      exact srl_and_one _ _ (Nat.mod_lt _ (by decide))
    have hbit01 : bit.val w = 0#64 ∨ bit.val w = 1#64 := by
      rw [hbitVal]; cases slotIsSource w stmt g n <;> simp
    apply (bitMaskW_sound w bit hbit01).step; intro mask hmask
    apply (andW_sound w _ _).step; intro contrib hcontrib
    apply (addNoOverflowW_sound w acc contrib).weaken; intro acc' hacc'
    have hcontribNat : (contrib.val w).toNat =
        if slotIsSource w stmt g n then (qty[n]!.val w).toNat else 0 := by
      rw [hcontrib, WWord.eval_lin, WWord.eval_lin, hmask, hbitVal]
      cases slotIsSource w stmt g n
      · simp
      · simp only [ite_true, show 0xFFFFFFFFFFFFFFFF#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    omega

/-- Enforce the 4-word masked equality `∀ k < 4, (active &&& note[k]) = expected[k]`. -/
def assertMaskedEq4W (active : WWord) (note : WVec 4) (stmt : Array WWord) (cmOff : Nat) :
    Nat → SlabM Unit
  | 0 => pure ()
  | k + 1 => do
    assertMaskedEq4W active note stmt cmOff k
    emitRow ⟨active.lin, note.words[k]!.lin, stmt[cmOff + k]!.lin⟩

@[simp] theorem assertMaskedEq4W_pubIoRev (active : WWord) (note : WVec 4) (stmt : Array WWord)
    (cmOff k : Nat) (s : SlabSt) :
    ((assertMaskedEq4W active note stmt cmOff k).run s).2.pubIoRev = s.pubIoRev := by
  induction k generalizing s with
  | zero => rfl
  | succ m ih => simp only [assertMaskedEq4W, SlabM.run_bind, emitRow_pubIoRev, ih]

theorem assertMaskedEq4W_sound (w : Nat → BitVec 64) (active : WWord) (note : WVec 4)
    (stmt : Array WWord) (cmOff : Nat) :
    ∀ k, SlabSound w (assertMaskedEq4W active note stmt cmOff k)
      (fun _ => ∀ j < k, (active.val w &&& note.words[j]!.val w) = stmt[cmOff + j]!.val w)
  | 0 => SlabSound.pure w () (fun _ h => nomatch h)
  | k + 1 => by
    unfold assertMaskedEq4W
    apply (assertMaskedEq4W_sound w active note stmt cmOff k).step; intro _ hprev
    apply (emitRow_sound w _).weaken; intro _ hrow j hj
    by_cases hjk : j = k
    · subst k
      have : ((active.val w &&& note.words[j]!.val w) ^^^ stmt[cmOff + j]!.val w) = 0#64 := by
        simpa [SlabAndRow.Sat, WWord.eval_lin] using hrow
      exact BitVec.xor_eq_zero_iff.1 this
    · exact hprev j (by omega)

/-- Enforce collateral backing and gated `DRGPN5` note commitment binding for source good `g`. -/
def checkGoodEscrowW (qty stmt goodAmounts goodOwners goodSalts : Array WWord)
    (zero : WWord) (tag : WVec 4) (g : Nat) : SlabM Unit := do
  let goodNeed ← sourceGoodAccumW qty stmt zero g totalSlots
  let active := stmt[goodActiveOff + g]!
  emitRow ⟨active.lin.xor (.const 0xFFFFFFFFFFFFFFFF#64), goodNeed.lin, SlabLin.zero⟩
  assertLeW goodNeed goodAmounts[g]!
  let gAsset := subVec stmt (goodAssetsOff + g * 4) 4
  let gOwner := subVec goodOwners (g * 4) 4
  let gSalt := subVec goodSalts (g * 3) 3
  let gNote ← turboShake1BlockW PanZk.Pool.Pool5Spend.note5Tag
    (gAsset ++w WVec.ofSingle goodAmounts[g]! ++w gOwner ++w tag ++w gSalt)
  assertMaskedEq4W active gNote stmt (goodCmsOff + g * 4) 4

@[simp] theorem checkGoodEscrowW_pubIoRev (qty stmt goodAmounts goodOwners goodSalts : Array WWord)
    (zero : WWord) (tag : WVec 4) (g : Nat) (s : SlabSt) :
    ((checkGoodEscrowW qty stmt goodAmounts goodOwners goodSalts zero tag g).run s).2.pubIoRev =
      s.pubIoRev := by
  simp only [checkGoodEscrowW, SlabM.run_bind, sourceGoodAccumW_pubIoRev, emitRow_pubIoRev,
    assertLeW_pubIoRev, turboShake1BlockW_pubIoRev, assertMaskedEq4W_pubIoRev]

/-- Per-good escrow guarantee proven by `checkGoodEscrowW`. -/
def GoodEscrowValid (w : Nat → BitVec 64) (qty stmt goodAmounts goodOwners goodSalts : Array WWord)
    (tag : WVec 4) (g : Nat) : Prop :=
  let need := ((List.range totalSlots).map fun j =>
    if slotIsSource w stmt g j then (qty[j]!.val w).toNat else 0).sum
  let active := stmt[goodActiveOff + g]!.val w
  let gAsset := (subVec stmt (goodAssetsOff + g * 4) 4).vals w
  let gOwner := (subVec goodOwners (g * 4) 4).vals w
  let gSalt := (subVec goodSalts (g * 3) 3).vals w
  let gNote := turboShake1Block32 PanZk.Pool.Pool5Spend.note5Tag
    (gAsset ++ [goodAmounts[g]!.val w] ++ gOwner ++ tag.vals w ++ gSalt) 0x1F
  ((active ^^^ 0xFFFFFFFFFFFFFFFF#64) &&& BitVec.ofNat 64 need) = 0#64 ∧
  need ≤ (goodAmounts[g]!.val w).toNat ∧
  ∀ k < 4, (active &&& gNote.getD k 0#64) = stmt[goodCmsOff + g * 4 + k]!.val w

theorem checkGoodEscrowW_sound (w : Nat → BitVec 64)
    (qty stmt goodAmounts goodOwners goodSalts : Array WWord)
    (zero : WWord) (hz : zero.val w = 0#64) (tag : WVec 4) (g : Nat) :
    SlabSound w (checkGoodEscrowW qty stmt goodAmounts goodOwners goodSalts zero tag g)
      (fun _ => GoodEscrowValid w qty stmt goodAmounts goodOwners goodSalts tag g) := by
  unfold checkGoodEscrowW
  apply (sourceGoodAccumW_sound w qty stmt zero hz g totalSlots).step; intro goodNeed hneed
  apply (emitRow_sound w _).step; intro _ hinact
  apply (assertLeW_sound w goodNeed goodAmounts[g]!).step; intro _ hle
  apply (turboShake1BlockW_sound w PanZk.Pool.Pool5Spend.note5Tag _ 0x1F).step; intro gNote hnote
  apply (assertMaskedEq4W_sound w stmt[goodActiveOff + g]! gNote stmt (goodCmsOff + g * 4) 4).weaken
  intro _ hmask
  have hgnEq : goodNeed.val w = BitVec.ofNat 64
      (((List.range totalSlots).map fun j =>
        if slotIsSource w stmt g j then (qty[j]!.val w).toNat else 0).sum) := by
    rw [← hneed, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hinact' : ((stmt[goodActiveOff + g]!.val w ^^^ 0xFFFFFFFFFFFFFFFF#64) &&&
      BitVec.ofNat 64 (((List.range totalSlots).map fun j =>
        if slotIsSource w stmt g j then (qty[j]!.val w).toNat else 0).sum)) = 0#64 := by
    rw [← hgnEq]
    simpa [SlabAndRow.Sat, eval_xor, eval_zero, eval_const, WWord.eval_lin] using hinact
  have hle' : ((List.range totalSlots).map fun j =>
      if slotIsSource w stmt g j then (qty[j]!.val w).toNat else 0).sum ≤
      (goodAmounts[g]!.val w).toNat := by rw [← hneed]; exact hle
  have hbody : ((subVec stmt (goodAssetsOff + g * 4) 4 ++w WVec.ofSingle goodAmounts[g]! ++w
      subVec goodOwners (g * 4) 4 ++w tag ++w subVec goodSalts (g * 3) 3).vals w) =
      (subVec stmt (goodAssetsOff + g * 4) 4).vals w ++ [goodAmounts[g]!.val w] ++
      (subVec goodOwners (g * 4) 4).vals w ++ tag.vals w ++
      (subVec goodSalts (g * 3) 3).vals w := by
    simp [WVec.vals_append, WVec.vals_ofSingle, List.append_assoc]
  refine ⟨hinact', hle', fun k hk => ?_⟩
  have hkword : (gNote.vals w).getD k 0#64 = gNote.words[k]!.val w := by
    have hlen : k < gNote.words.length := by rw [gNote.len_eq]; exact hk
    rw [WVec.vals, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
      Option.map_some, Option.getD_some, getElem!_pos _ k hlen]
  rw [← hbody, ← hnote, hkword]
  exact hmask k hk

/-- Check all goods `0..n-1` for source-good collateral & gated `DRGPN5` note commitments. -/
def checkAllGoodEscrowsW (qty stmt goodAmounts goodOwners goodSalts : Array WWord)
    (zero : WWord) (tag : WVec 4) : Nat → SlabM Unit
  | 0 => pure ()
  | n + 1 => do
    checkAllGoodEscrowsW qty stmt goodAmounts goodOwners goodSalts zero tag n
    checkGoodEscrowW qty stmt goodAmounts goodOwners goodSalts zero tag n

@[simp] theorem checkAllGoodEscrowsW_pubIoRev
    (qty stmt goodAmounts goodOwners goodSalts : Array WWord) (zero : WWord) (tag : WVec 4)
    (n : Nat) (s : SlabSt) :
    ((checkAllGoodEscrowsW qty stmt goodAmounts goodOwners goodSalts zero tag n).run s).2.pubIoRev =
      s.pubIoRev := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [checkAllGoodEscrowsW, SlabM.run_bind, checkGoodEscrowW_pubIoRev, ih]

theorem checkAllGoodEscrowsW_sound (w : Nat → BitVec 64)
    (qty stmt goodAmounts goodOwners goodSalts : Array WWord)
    (zero : WWord) (hz : zero.val w = 0#64) (tag : WVec 4) :
    ∀ n, SlabSound w (checkAllGoodEscrowsW qty stmt goodAmounts goodOwners goodSalts zero tag n)
      (fun _ => ∀ g < n, GoodEscrowValid w qty stmt goodAmounts goodOwners goodSalts tag g)
  | 0 => SlabSound.pure w () (fun _ h => nomatch h)
  | n + 1 => by
    unfold checkAllGoodEscrowsW
    apply (checkAllGoodEscrowsW_sound w qty stmt goodAmounts goodOwners goodSalts zero hz tag n).step
    intro _ hprev
    apply (checkGoodEscrowW_sound w qty stmt goodAmounts goodOwners goodSalts zero hz tag n).weaken
    intro _ hlast g hg
    by_cases hgn : g = n
    · subst hgn; exact hlast
    · exact hprev g (by omega)

/-- The existing schedule digest absorbs the domain prefix `"ssq/flow-curve/schedule/v1"` and
    all 256 little-endian lot quantities into the Keccak rate, followed by TurboSHAKE padding. -/
def scheduleDigest (lots : WVec 256) : SlabM (WVec 4) := do
  let pfx := "ssq/flow-curve/schedule/v1".toUTF8.data.toList
  let bytes := pfx.length + 8 * 256
  let blocks := bytes / 136 + 1
  let padded := fun i =>
    pfx.getD i (0 : UInt8) ^^^ (if i = bytes then 0x1f else 0) ^^^
      (if i + 1 = blocks * 136 then 0x80 else 0)
  let prev ← forN blocks (none : Option Nat) fun block prev => do
    let scratch ← allocPrivVec 325
    let base := scratch.words.head!.idx
    let _ ← forN 25 () fun j _ => do
      let wordIdx := block * 17 + j
      let input : SlabLin := if j < 17 then
        ⟨limbOfBytes padded wordIdx, absorbTerms wordIdx pfx.length lots.indices⟩ else SlabLin.zero
      let old := (prev.map fun k => SlabLin.word (k + j)).getD SlabLin.zero
      emitRow (SlabAndRow.eqLin (SlabLin.word (base + j)) (input.xor old))
    emitRows (emitTurboShake12OneBlock base)
    return some (base + 300)
  return Shape.consecutive (prev.getD 0) 4

/- The schedule starts at a non-word-aligned byte offset. Specify each absorbed
limb by bits of the *values*, independently of the circuit's wire shifts. -/
def schedulePrefix := "ssq/flow-curve/schedule/v1".toUTF8.data.toList
def scheduleBytes := schedulePrefix.length + 8 * 256
def scheduleBlocks := scheduleBytes / 136 + 1

def schedulePad (i : Nat) : UInt8 :=
  schedulePrefix.getD i 0 ^^^ (if i = scheduleBytes then 0x1f else 0) ^^^
    (if i + 1 = scheduleBlocks * 136 then 0x80 else 0)

def scheduleLimb (lots : List (BitVec 64)) (k : Nat) : BitVec 64 :=
  limbOfBytes schedulePad k ^^^
    (BitVec.ofBoolListLE ((List.range 64).map fun i =>
      decide (8 * schedulePrefix.length ≤ 64 * k + i) &&
        wordsBit lots (64 * k + i - 8 * schedulePrefix.length))).cast (by simp)

def scheduleState (lots : List (BitVec 64)) : Nat → Nat → BitVec 64
  | 0 => fun _ => 0#64
  | n + 1 => keccakP12 (fun j =>
      (if j < 17 then scheduleLimb lots (n * 17 + j) else 0#64) ^^^ scheduleState lots n j)

def scheduleDigestSpec (lots : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 4).map (scheduleState lots scheduleBlocks)

private theorem scheduleLimb_eval (w : Nat → BitVec 64) (lots : WVec 256) (k : Nat) :
    (SlabLin.mk (limbOfBytes schedulePad k) (absorbTerms k schedulePrefix.length lots.indices)).eval w =
      scheduleLimb (lots.vals w) k := by
  rw [eval_eq, scheduleLimb]
  apply congrArg (fun x => limbOfBytes schedulePad k ^^^ x)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [absorbTerms_bit w k i hi, WVec.map_indices, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD, hi]

private theorem scheduleRows (w : Nat → BitVec 64) (r : Nat → SlabAndRow) :
    ∀ n, SlabSound w (forN n () fun i _ => emitRow (r i))
      (fun _ => ∀ i < n, (r i).Sat w)
  | 0 => SlabSound.pure w () (fun _ h => nomatch h)
  | n + 1 => by
    unfold forN
    apply (scheduleRows w r n).step; intro _ h
    apply (emitRow_sound w (r n)).weaken; intro _ hr i hi
    by_cases e : i = n
    · exact e.symm ▸ hr
    · exact h i (by omega)

private theorem scheduleLoop (w : Nat → BitVec 64)
    (f : Nat → Option Nat → SlabM (Option Nat))
    (inv : Nat → Option Nat → Prop) (init : inv 0 none)
    (step : ∀ n prev, inv n prev → SlabSound w (f n prev) (inv (n + 1))) :
    ∀ n, SlabSound w (forN n none f) (inv n)
  | 0 => SlabSound.pure w none init
  | n + 1 => by
    unfold forN
    exact (scheduleLoop w f inv init step n).step (step n)

/-- All 25 state words are carried between permutations, including the eight
capacity limbs. Extract the four output words only after the final permutation. -/
theorem scheduleDigest_sound (w : Nat → BitVec 64) (lots : WVec 256) :
    SlabSound w (scheduleDigest lots) (fun d => d.vals w = scheduleDigestSpec (lots.vals w)) := by
  let inv := fun (n : Nat) (prev : Option Nat) =>
    (prev = none → n = 0) ∧ ∀ j < 25,
      ((prev.map fun k => SlabLin.word (k + j)).getD SlabLin.zero).eval w =
        scheduleState (lots.vals w) n j
  unfold scheduleDigest
  refine (scheduleLoop w _ inv ⟨fun _ => rfl, fun _ _ => rfl⟩ ?_ scheduleBlocks).step ?_
  · intro n prev hp
    apply (allocPrivVec_sound w 325).step; intro scratch _
    let base := scratch.words.head!.idx
    let row := fun j => SlabAndRow.eqLin (SlabLin.word (base + j))
      ((if j < 17 then SlabLin.mk (limbOfBytes schedulePad (n * 17 + j))
        (absorbTerms (n * 17 + j) schedulePrefix.length lots.indices) else SlabLin.zero).xor
        ((prev.map fun k => SlabLin.word (k + j)).getD SlabLin.zero))
    apply (scheduleRows w row 25).step; intro _ hrow
    apply (emitRows_sound w (emitTurboShake12OneBlock base)).step; intro _ hperm
    refine SlabSound.pure w _ ⟨by simp, fun i hi => ?_⟩
    rw [Option.map_some, Option.getD_some, eval_word]
    change w (base + 300 + i) = scheduleState (lots.vals w) (n + 1) i
    rw [turboShake12OneBlock_out base w hperm i hi, scheduleState]
    refine keccakRounds_congr ?_ 12 i hi
    intro j hj
    have h := hrow j hj
    unfold row at h
    rw [eqLin_sat_iff, eval_word, eval_xor, hp.2 j hj] at h
    rw [h]
    split
    · rw [scheduleLimb_eval]
    · rw [eval_zero]
  · intro prev h
    cases prev with
    | none => exact False.elim ((Nat.ne_of_gt (show 0 < scheduleBlocks from Nat.succ_pos _)) (h.1 rfl))
    | some k =>
      refine SlabSound.pure w _ ?_
      simp only [Shape.consecutive, Option.getD_some, WVec.vals, List.map_map, scheduleDigestSpec]
      apply List.map_congr_left; intro j hj
      have hj' := h.2 j (by have := List.mem_range.mp hj; omega)
      rw [Option.map_some, Option.getD_some, eval_word] at hj'
      exact hj'

/-- The venue and all 256 lot quantities fix the tag shared by the cash
commitment and the per-good escrow commitments. -/
def scheduleTag (venue lots : List (BitVec 64)) :=
  turboShake1Block32 PanZk.Pool.FlowKeeperSettle.flowTagBytes
    (venue ++ scheduleDigestSpec lots ++ [0#64]) 0x1F

/-- A zero-price order can be funded entirely by goods. Cash outlay is
strictly positive exactly when some occupied slot has positive outlay. -/
theorem cost_positive_iff (qty outlay : Nat → Nat) (n : Nat) :
    0 < ((List.range n).map fun j => qty j * outlay j).sum ↔
      ∃ j < n, 0 < qty j ∧ 0 < outlay j := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hn
    apply (Nat.ne_of_gt h)
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    by_cases q : qty j = 0
    · rw [q, Nat.zero_mul]
    · have e : outlay j = 0 := Nat.eq_zero_of_not_pos fun o =>
        hn ⟨j, List.mem_range.mp hj, Nat.pos_of_ne_zero q, o⟩
      rw [e, Nat.mul_zero]
  · rintro ⟨j, hj, hq, ho⟩
    apply Nat.pos_of_ne_zero; intro h
    exact (Nat.ne_of_gt (Nat.mul_pos hq ho)) (List.sum_eq_zero_iff_forall_eq_nat.mp h _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

private theorem forN_noPub {α : Type} {n : Nat} {a : α} {f : Nat → α → SlabM α}
    (h : ∀ i x, NoPub (f i x)) : NoPub (forN n a f) :=
  forN_pubIoRev n a f h

theorem scheduleDigest_noPub (lots : WVec 256) : NoPub (scheduleDigest lots) := by
  unfold scheduleDigest
  refine NoPub.bind (forN_noPub ?_) (fun _ => NoPub.pure _)
  intro block prev
  refine NoPub.bind (allocPrivVec_pubIoRev 325) ?_
  intro scratch
  refine NoPub.bind (forN_noPub ?_) ?_
  · exact fun _ _ => emitRow_pubIoRev _
  · exact fun _ => NoPub.bind (emitRows_pubIoRev _) (fun _ => NoPub.pure _)

@[simp] theorem scheduleDigest_pubIoRev (lots : WVec 256) (s : SlabSt) :
    ((scheduleDigest lots).run s).2.pubIoRev = s.pubIoRev := scheduleDigest_noPub lots s

/-- Handles to the primary witness arrays allocated at the head of `relationBodyM`. -/
structure WitnessWires where
  stmt : Array WWord
  qty : Array WWord
  small : Array WWord
  amount : WWord
  owner : WVec 4
  salt : WVec 3
  goodAmounts : Array WWord
  goodOwners : Array WWord
  goodSalts : Array WWord
  bankBase : Nat
  tag : WVec 4

/-- Core prefix of `relationBodyM` enforcing compact 4-word `pubIo` binding, slot ceilings,
    non-zero volume, cash collateral, cash `DRGPN5` note commitment, and all 8 source-good
    collateral + gated `DRGPN5` note commitments. -/
def relationPrefixM (stmtHash : WVec 4) : SlabM (WitnessWires × WWord × WWord × WWord × WWord) := do
  let stmtVec ← allocPrivVec admitStmtWords
  let lots ← allocPrivVec 256
  let small ← allocPrivVec (smallPolys * 256)
  let amount ← allocPrivWord
  let owner ← allocPrivVec 4
  let salt ← allocPrivVec 3
  let goodAmountsVec ← allocPrivVec maxRootGoods
  let goodOwnersVec ← allocPrivVec (4 * maxRootGoods)
  let goodSaltsVec ← allocPrivVec (3 * maxRootGoods)
  let bankBase ← allocBank admitBankBlocks
  let stmt := stmtVec.words.toArray
  let qty := lots.words.toArray
  let z := small.words.toArray
  let goodAmounts := goodAmountsVec.words.toArray
  let goodOwners := goodOwnersVec.words.toArray
  let goodSalts := goodSaltsVec.words.toArray
  let stmtDigest ← turboShakeWordsW bankBase admitStmtPrefix stmt
  assertEqVec stmtHash stmtDigest
  let zero ← literal 0
  let one ← literal 1
  let eight ← literal 8
  let twiceU ← literal (2 * (4 + 2 ^ 15))
  let twiceW ← literal (2 * (4 + 2 ^ 17))
  let (volume, cost) ← slotBoundsAndOutlayW qty stmt zero totalSlots
  assertNonZeroW volume
  assertLeW volume stmt[12]!
  assertLeW cost amount
  let digest ← scheduleDigest lots
  let venue := subVec stmt 0 4
  let cash := subVec stmt 4 4
  let cm := subVec stmt 8 4
  let tag ← turboShake1BlockW PanZk.Pool.FlowKeeperSettle.flowTagBytes
    (venue ++w digest ++w WVec.ofSingle zero)
  let note ← turboShake1BlockW PanZk.Pool.Pool5Spend.note5Tag
    (cash ++w WVec.ofSingle amount ++w owner ++w tag ++w salt)
  assertEqVec cm note
  checkAllGoodEscrowsW qty stmt goodAmounts goodOwners goodSalts zero tag maxRootGoods
  return (⟨stmt, qty, z, amount, owner, salt, goodAmounts, goodOwners, goodSalts, bankBase, tag⟩,
    one, eight, twiceU, twiceW)

theorem relationPrefixM_noPub (stmtHash : WVec 4) : NoPub (relationPrefixM stmtHash) := by
  intro s
  unfold relationPrefixM
  simp only [SlabM.run_bind, SlabM.run_pure, allocPrivVec_pubIoRev, allocPrivWord_pubIoRev,
    Dsig.Compiler.SlabHashBank.allocBank_pubIoRev, turboShakeWordsW_pubIoRev, assertEqVec_pubIoRev,
    literal_pubIoRev, slotBoundsAndOutlayW_pubIoRev, assertNonZeroW_pubIoRev, assertLeW_pubIoRev,
    scheduleDigest_pubIoRev, turboShake1BlockW_pubIoRev, checkAllGoodEscrowsW_pubIoRev]

/-- Encryption noise bounds and both CRT prime-limb NTT equations using `SlabDivWide`-backed
    `Dealer.residue` and `Dealer.transform`. -/
def relationNttM (w : WitnessWires) (one eight twiceU twiceW : WWord) : SlabM Unit := do
  let _ ← forN (smallPolys * 256) () fun j _ =>
    assertLeW w.small[j]! (if j < rank * 256 then eight else if j < 2 * rank * 256 then twiceU else twiceW)
  let _ ← forN 2 () fun limb _ => do
    let prime := if limb = 0 then q0 else q1
    let psi := if limb = 0 then psi0 else psi1
    let q ← literal prime
    let delta ← literal (flowDelta % prime)
    let roots ← forN 255 #[one] fun j roots => do
      let rt ← literal (zetaAt prime psi (j + 1))
      return roots.push rt
    let hats ← forN smallPolys #[] fun j hats => do
      let h ← transform q one roots (w.small.extract (j * 256) ((j + 1) * 256))
      return hats.push h
    let message ← transform q one roots w.qty true
    forN (rank + 1) () fun row _ =>
      forN 256 () fun k _ => do
        let acc ← forN rank hats[rank + row]![k]! fun col acc => do
          let a := w.stmt[paramsOff + (limb * limbPolys + row * rank + col) * 256 + k]!
          let prod ← residue a hats[col]![k]! q
          addTerm col acc prod one q
        let acc ← if row == rank then do
            let msgTerm ← residue delta message[k]! q
            addNoOverflowW acc msgTerm
          else pure acc
        let reduced ← residue acc one q
        assertEqW reduced w.stmt[paramsOff + (limb * limbPolys + (rank + 1) * rank + row) * 256 + k]!

theorem relationNttM_noPub (w : WitnessWires) (one eight twiceU twiceW : WWord) :
    NoPub (relationNttM w one eight twiceU twiceW) := by
  unfold relationNttM
  refine NoPub.bind (forN_noPub fun _ _ => assertLeW_pubIoRev _ _) ?_
  intro _
  refine NoPub.bind (forN_noPub ?_) (fun _ => NoPub.pure _)
  intro limb _
  refine NoPub.bind (literal_pubIoRev _) ?_
  intro q
  refine NoPub.bind (literal_pubIoRev _) ?_
  intro delta
  refine NoPub.bind (forN_noPub ?_) ?_
  · exact fun _ _ => NoPub.bind (literal_pubIoRev _) (fun _ => NoPub.pure _)
  intro roots
  refine NoPub.bind (forN_noPub ?_) ?_
  · exact fun _ _ => NoPub.bind (transform_pubIoRev _ _ _ _ _) (fun _ => NoPub.pure _)
  intro hats
  refine NoPub.bind (transform_pubIoRev _ _ _ _ _) ?_
  intro message
  refine forN_noPub fun row _ => forN_noPub fun k _ => ?_
  refine NoPub.bind (forN_noPub ?_) ?_
  · exact fun _ _ => NoPub.bind (residue_pubIoRev _ _ _) (fun _ => addTerm_pubIoRev _ _ _ _ _)
  intro acc
  by_cases last : (row == rank) = true
  · simp only [last, ite_true]
    refine NoPub.bind (residue_pubIoRev _ _ _) ?_
    intro term
    refine NoPub.bind (addNoOverflowW_pubIoRev _ _) ?_
    exact fun _ => NoPub.bind (residue_pubIoRev _ _ _) (fun _ => assertEqW_pubIoRev _ _)
  · simp only [last, pure_bind]
    exact NoPub.bind (residue_pubIoRev _ _ _) (fun _ => assertEqW_pubIoRev _ _)

/-- Full compact-`pubIo` admission body (`pubIo = 4` words = 32-byte commitment to all
    `346,741` statement words). -/
def relationBodyM (stmtHash : WVec 4) : SlabM WitnessWires := do
  let (wires, one, eight, twiceU, twiceW) ← relationPrefixM stmtHash
  relationNttM wires one eight twiceU twiceW
  return wires

theorem relationBodyM_noPub (stmtHash : WVec 4) : NoPub (relationBodyM stmtHash) := by
  unfold relationBodyM
  refine NoPub.bind (relationPrefixM_noPub stmtHash) ?_
  rintro ⟨wires, one, eight, twiceU, twiceW⟩
  exact NoPub.bind (relationNttM_noPub wires one eight twiceU twiceW) (fun _ => NoPub.pure _)

/-- Compact 4-word `pubIo` `RootFlowAdmission` circuit backed by one `SlabHashBank` block. -/
noncomputable def circuit : SlabCircuit :=
  withBank 4 relationBodyM admitBankBase admitBankBlocks

/-- Funding and commitment checks of `RootFlowAdmission.circuit`: every satisfying witness for `4`-word
    `pubIo = io` enforces:
    1. Exact compact `pubIo` TurboSHAKE256 binding to all `346,741` statement words;
    2. Slot ceilings `qty[j] ≤ bounds[j]`, non-zero volume `0 < volume ≤ cap`, and bounded cash
       outlay `cost ≤ cashAmount`;
    3. The exact schedule tag shared by the cash and source-good commitments;
    4. For every good `g < 8`, exact source-good supply `goodNeed g ≤ goodAmount[g]`, zero supply
       on inactive goods, and gated `DRGPN5` escrow note commitment binding (closing unbacked sell
       and zero-limit spread spoofing). -/
theorem circuit_sound {io : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : circuit.Sat io w) :
    let wires := Dsig.Compiler.SlabHashBank.wiresOf 4 relationBodyM
    io = turboShakeWordsSpec admitStmtPrefix.toList (wires.stmt.toList.map fun x => x.val w) ∧
    (∀ j < totalSlots, (wires.qty[j]!.val w).toNat ≤ (wires.stmt[boundsOff + j]!.val w).toNat) ∧
    0 < ((List.range totalSlots).map fun j => (wires.qty[j]!.val w).toNat).sum ∧
    ((List.range totalSlots).map fun j => (wires.qty[j]!.val w).toNat).sum ≤
      (wires.stmt[12]!.val w).toNat ∧
    ((List.range totalSlots).map fun j =>
        (wires.qty[j]!.val w).toNat * (wires.stmt[outlayOff + j]!.val w).toNat).sum ≤
      (wires.amount.val w).toNat ∧
    wires.tag.vals w = scheduleTag ((subVec wires.stmt 0 4).vals w)
      (wires.qty.toList.map fun x => x.val w) ∧
    (subVec wires.stmt 8 4).vals w =
      turboShake1Block32 PanZk.Pool.Pool5Spend.note5Tag
        ((subVec wires.stmt 4 4).vals w ++ [wires.amount.val w] ++ wires.owner.vals w ++
          wires.tag.vals w ++ wires.salt.vals w) 0x1F ∧
    (∀ g < maxRootGoods,
      GoodEscrowValid w wires.qty wires.stmt wires.goodAmounts wires.goodOwners wires.goodSalts
        wires.tag g) ∧
    wires.qty.size = 256 ∧
    (0 < ((List.range totalSlots).map fun j =>
        (wires.qty[j]!.val w).toNat * (wires.stmt[outlayOff + j]!.val w).toNat).sum ↔
      ∃ j < totalSlots, 0 < (wires.qty[j]!.val w).toNat ∧
        0 < (wires.stmt[outlayOff + j]!.val w).toNat) := by
  have hsound : ∀ (p : WVec 4), p.vals w = io →
      (∀ i, i < admitBankBlocks →
        ∀ r ∈ emitTurboShake12OneBlock (slot admitBankBase i), r.Sat w) →
      SlabSound w (relationBodyM p) (fun wires =>
        (wires.bankBase = admitBankBase →
          io = turboShakeWordsSpec admitStmtPrefix.toList (wires.stmt.toList.map fun x => x.val w)) ∧
        (∀ j < totalSlots, (wires.qty[j]!.val w).toNat ≤ (wires.stmt[boundsOff + j]!.val w).toNat) ∧
        0 < ((List.range totalSlots).map fun j => (wires.qty[j]!.val w).toNat).sum ∧
        ((List.range totalSlots).map fun j => (wires.qty[j]!.val w).toNat).sum ≤
          (wires.stmt[12]!.val w).toNat ∧
        ((List.range totalSlots).map fun j =>
            (wires.qty[j]!.val w).toNat * (wires.stmt[outlayOff + j]!.val w).toNat).sum ≤
          (wires.amount.val w).toNat ∧
        wires.tag.vals w = scheduleTag ((subVec wires.stmt 0 4).vals w)
          (wires.qty.toList.map fun x => x.val w) ∧
        (subVec wires.stmt 8 4).vals w =
          turboShake1Block32 PanZk.Pool.Pool5Spend.note5Tag
            ((subVec wires.stmt 4 4).vals w ++ [wires.amount.val w] ++ wires.owner.vals w ++
              wires.tag.vals w ++ wires.salt.vals w) 0x1F ∧
        (∀ g < maxRootGoods,
          GoodEscrowValid w wires.qty wires.stmt wires.goodAmounts wires.goodOwners wires.goodSalts
            wires.tag g) ∧ wires.qty.size = 256) := by
    intro p hp hbank
    simp only [relationBodyM, relationPrefixM, bind_assoc, pure_bind]
    apply (allocPrivVec_sound w admitStmtWords).step; intro stmtVec _
    apply (allocPrivVec_sound w 256).step; intro lots _
    apply (allocPrivVec_sound w (smallPolys * 256)).step; intro small _
    apply (allocPrivWord_sound w).step; intro amount _
    apply (allocPrivVec_sound w 4).step; intro owner _
    apply (allocPrivVec_sound w 3).step; intro salt _
    apply (allocPrivVec_sound w maxRootGoods).step; intro goodAmountsVec _
    apply (allocPrivVec_sound w (4 * maxRootGoods)).step; intro goodOwnersVec _
    apply (allocPrivVec_sound w (3 * maxRootGoods)).step; intro goodSaltsVec _
    apply (⟨fun _ _ => trivial⟩ : SlabSound w (allocBank admitBankBlocks) (fun _ => True)).step
    intro bankBase _
    have hstmtLen : stmtVec.words.toArray.size = admitStmtWords := by simp [WVec.len_eq]
    have hbankStep : SlabSound w (turboShakeWordsW bankBase admitStmtPrefix stmtVec.words.toArray)
        (fun d => bankBase = admitBankBase →
          d.vals w = turboShakeWordsSpec admitStmtPrefix.toList
            (stmtVec.words.toArray.toList.map fun x => x.val w)) := by
      by_cases hb : bankBase = admitBankBase
      · subst hb
        have hbank' : ∀ i, i < spongeBlockCount (admitStmtPrefix.size + stmtVec.words.toArray.size) →
            ∀ r ∈ emitTurboShake12OneBlock (slot admitBankBase i), r.Sat w := by
          rw [hstmtLen]; exact hbank
        exact (turboShakeWordsW_sound w admitBankBase admitStmtPrefix _ hbank').weaken fun _ hd _ => hd
      · exact ⟨fun _ _ h => absurd h hb⟩
    apply hbankStep.step; intro stmtDigest hdig
    apply (assertEqVec_sound w p stmtDigest).step; intro _ hpEq
    apply (literal_sound w 0).step; intro zero hzero
    apply (literal_sound w 1).step; intro one _
    apply (literal_sound w 8).step; intro eight _
    apply (literal_sound w (2 * (4 + 2 ^ 15))).step; intro twiceU _
    apply (literal_sound w (2 * (4 + 2 ^ 17))).step; intro twiceW _
    apply (slotBoundsAndOutlayW_sound w lots.words.toArray stmtVec.words.toArray zero hzero totalSlots).step
    intro ⟨vol, cost⟩ ⟨hbounds, hvol, hcost⟩
    dsimp only at hvol hcost
    apply (assertNonZeroW_sound w vol).step; intro _ hnz
    apply (assertLeW_sound w vol stmtVec.words.toArray[12]!).step; intro _ hcap
    apply (assertLeW_sound w cost amount).step; intro _ hcash
    apply (scheduleDigest_sound w lots).step
    intro digest hdigest
    apply (turboShake1BlockW_sound w PanZk.Pool.FlowKeeperSettle.flowTagBytes _ 0x1F).step
    intro tag htag
    apply (turboShake1BlockW_sound w PanZk.Pool.Pool5Spend.note5Tag _ 0x1F).step
    intro note hnote
    apply (assertEqVec_sound w (subVec stmtVec.words.toArray 8 4) note).step
    intro _ hcmEq
    apply (checkAllGoodEscrowsW_sound w lots.words.toArray stmtVec.words.toArray
      goodAmountsVec.words.toArray goodOwnersVec.words.toArray goodSaltsVec.words.toArray
      zero hzero tag maxRootGoods).step
    intro _ hgoods
    apply (⟨fun _ _ => trivial⟩ : SlabSound w (relationNttM _ one eight twiceU twiceW) (fun _ => True)).step
    intro _ _
    refine SlabSound.pure w _ ⟨?_, hbounds, ?_, ?_, ?_, ?_, ?_, hgoods, by simp [WVec.len_eq]⟩
    · intro hbb; exact hp.symm.trans (hpEq.trans (hdig hbb))
    · have hpos : (vol.val w).toNat ≠ 0 :=
        fun hz => hnz (BitVec.eq_of_toNat_eq (by simpa using hz))
      exact hvol ▸ Nat.pos_of_ne_zero hpos
    · exact hvol ▸ hcap
    · exact hcost ▸ hcash
    · dsimp only
      rw [htag, WVec.vals_append, WVec.vals_append, WVec.vals_ofSingle, hzero, hdigest,
        scheduleTag, List.append_assoc, show lots.vals w = lots.words.map (fun x => x.val w) from rfl]
    · have hbody : ((subVec stmtVec.words.toArray 4 4 ++w WVec.ofSingle amount ++w owner ++w tag ++w salt).vals w) =
          (subVec stmtVec.words.toArray 4 4).vals w ++ [amount.val w] ++ owner.vals w ++
          tag.vals w ++ salt.vals w := by
        simp [WVec.vals_append, WVec.vals_ofSingle, List.append_assoc]
      rw [hcmEq, hnote, hbody]
  have hmain := Dsig.Compiler.SlabHashBank.withBank_sound relationBodyM_noPub hsound hsat
  have hbase : (Dsig.Compiler.SlabHashBank.wiresOf 4 relationBodyM).bankBase = admitBankBase := by
    unfold Dsig.Compiler.SlabHashBank.wiresOf Dsig.Compiler.SlabHashBank.pubThen
      relationBodyM relationPrefixM
    simp only [SlabM.run_bind, SlabM.run_pure, allocPubVec, allocPrivVec, allocPrivWord,
      allocBank, SlabSt.empty, admitBankBase, admitStmtWords, paramsOff, sourceBitsOff,
      outlayOff, boundsOff, goodActiveOff, goodCmsOff, goodAssetsOff, maxRootGoods]
  obtain ⟨hio, hbounds, hvol, hcap, hcost, htag, hnote, hgoods, hlen⟩ := hmain
  exact ⟨hio hbase, hbounds, hvol, hcap, hcost, htag, hnote, hgoods, hlen,
    cost_positive_iff _ _ _⟩

/-- Even if the same tag wires occur in the cash and goods commitments,
a tag different from the one computed from the lots cannot pass. -/
#tooth wrong_schedule_tag_refused :
    ∀ {io : List (BitVec 64)} {w : Nat → BitVec 64},
      let wires := Dsig.Compiler.SlabHashBank.wiresOf 4 relationBodyM
      wires.tag.vals w ≠ scheduleTag ((subVec wires.stmt 0 4).vals w)
          (wires.qty.toList.map fun x => x.val w) →
        ¬ circuit.Sat io w := by
  intro io w wires bad sat
  exact bad (circuit_sound sat).2.2.2.2.2.1

/-- Compact `runOkFast`-verified harness covering every gadget used in `RootFlowAdmission`:
    `SlabHashBank` statement commitment, `bitMaskW`, `mulNoOverflowW`, `Dealer.residue`
    (`SlabDivWide`), `subNoUnderflowW`, and gated `DRGPN5` note check. -/
def gadgetHarnessBody (stmtHash : WVec 4) : SlabM Unit := do
  let stmt ← allocPrivVec 4
  let qty ← allocPrivVec 2
  let srcBits ← allocPrivVec 1
  let active ← allocPrivWord
  let goodAmt ← allocPrivWord
  let bankBase ← allocBank (spongeBlockCount (admitStmtPrefix.size + 4))
  let d ← turboShakeWordsW bankBase admitStmtPrefix stmt.words.toArray
  assertEqVec stmtHash d
  let zero ← literal 0
  let q ← literal q0
  let b0 ← andW (srcBits.words[0]!.shift (.srl 0)) (.const 1#64)
  let mask ← bitMaskW b0
  let contrib ← andW qty.words[0]!.lin mask.lin
  let need ← addNoOverflowW zero contrib
  assertLeW need goodAmt
  let outlay ← mulNoOverflowW qty.words[0]! stmt.words[0]!
  let r ← residue outlay qty.words[1]! q
  let _ ← subNoUnderflowW q r
  emitRow ⟨active.lin.xor (.const 0xFFFFFFFFFFFFFFFF#64), need.lin, SlabLin.zero⟩

def gadgetHarnessCircuit : SlabCircuit :=
  withBank 4 gadgetHarnessBody 13 (spongeBlockCount (admitStmtPrefix.size + 4))

#guard
  let c : Circuit := ⟨gadgetHarnessCircuit, []⟩
  let ins := List.range 13
  let ds := c.schedule ins
  c.base.pubIoWords == [0, 1, 2, 3] && !ds.isEmpty && c.runOkFast (fun _ => none) ins ds

#assert_std_axioms bitMaskW_sound slotBoundsAndOutlayW_sound sourceGoodAccumW_sound
  assertMaskedEq4W_sound checkGoodEscrowW_sound checkAllGoodEscrowsW_sound
  scheduleDigest_sound cost_positive_iff wrong_schedule_tag_refused
  relationPrefixM_noPub relationNttM_noPub relationBodyM_noPub circuit_sound

end PanZk.Pool.RootFlowAdmission
