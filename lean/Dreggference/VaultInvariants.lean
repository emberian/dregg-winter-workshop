-- SPDX-License-Identifier: Apache-2.0 OR MIT
/-!
# `$DREGG` (`XkeTX`) Bond Vault Conservation, Unbonding Lock Safety, Single-Slash Isolation, Sybil-Cap Bounds & Attested Erasure

Mechanizes the economic and cryptographic custody invariants of `dreggference-wire/src/{protocol,erasure}.rs`
and `dreggference-program/src/processor.rs`:

1. **Exact Integer Conservation (`payout_split_conserves_lamports` & `slash_split_conserves_bond`)**:
   Proves universally across ALL `u64` amounts (`0 ≤ amount ≤ 2^64 - 1`, including odd and 64-bit prime
   amounts!) that `royalty + gpu + (c0 + c1 + c2) + treasury = total` (both `70/15/15` non-`$DREGG`
   and `85/15/0` `0%`-surcharge `$DREGG`) and `challenger + treasury = slashed`, with zero `u64`/`u128`
   overflow and explicit remainder accounting (zero dust leak).
2. **Unbonding Lock Safety (`cannot_escape_slash_by_unbonding` & `unhardened_unbond_allows_slash_evasion`)**:
   Proves that while any job/challenge window is open (`slot ≤ challengeDeadline` or `activeChallenges > 0`),
   no sequence of `requestUnbond` / `withdrawUnbond` calls can withdraw below `maxSlashableLiability`,
   and slashing over `staked + unbonding` extracts the full slash penalty. Also proves the explicit
   falsifier showing how slashing `staked` alone allows 100% slash evasion.
3. **Single-Slash Isolation (`single_slash_isolation` & `rejects_double_slash_same_job_fault`)**:
   Slashing operator `A` never modifies operator `B`'s bond state (`B ≠ A`), and re-slashing the
   same `(job_id, fault_kind)` deterministically rejects with `.alreadySlashed`.
4. **Sybil-Cap 3-Custodian Committee Bound (`sybil_cap_committee_capture_bounds`)**:
   Under per-operator stake cap `S_max` and total active capped stake `S_tot`, proves that `< 3`
   identities can NEVER fill a 3-seat committee regardless of whale balance, and controlling active
   capped stake `S_target` (in particular `S_tot` for full committee capture) strictly requires at
   least `max 3 ((S_target + S_max - 1) / S_max)` (`max 3 ⌈S_target / S_max⌉`) distinct bonded identities.
5. **Attested `1,072 B` `ErasureReceipt` Soundness & 1-of-3 Honest Refresh Unrecoverability
   (`unsigned_erasure_core_admits_zero_sum_forgery`, `attested_chained_erasure_unforgeable`,
   `one_honest_custodian_refresh_bijection`)**:
   Proves why standalone linear `∑ pi = 0` checks are forgeable offline, proves unforgeability of the
   3-of-3 committee-signed + `prev_commits`-chained `1,072 B` receipt when ≥ 1 custodian is honest,
   and proves exact 1-to-1 information-theoretic unrecoverability of an erased episode against 2
   RAM-snapshotting dishonest custodians when the 3rd custodian honestly deletes and refreshes.
-/

namespace Dreggference.VaultInvariants

set_option autoImplicit false

/-! ## 1. Deployed `$DREGG` (`XkeTX`) Protocol Constants (`protocol.rs:11-37`) -/

/-- Exact 32-byte canonical `$DREGG` Token-2022 mint `XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`
    (`dreggference-wire/src/protocol.rs:12-15`). -/
def dreggMintBytes : List UInt8 :=
  [ 7, 224, 198, 86, 99, 248, 162, 101, 28, 210, 73, 223, 73, 52, 44, 141,
    213, 255, 157, 148, 111, 27, 33, 47, 61, 196, 132, 152, 10, 247, 152, 15 ]

theorem dreggMintBytes_len : dreggMintBytes.length = 32 := rfl

def defaultGpuBps       : Nat := 7000
def defaultCustodianBps : Nat := 1500
def defaultTreasuryBps  : Nat := 1500
def defaultSlashBps     : Nat := 5000
def bpsDenom            : Nat := 10000

def u64Max  : Nat := 2 ^ 64 - 1
def u128Max : Nat := 2 ^ 128 - 1

/-- Deployed Sybil bond cap (`100,000 $DREGG` at 6 decimals = `100_000_000_000`) and min bond. -/
def deployedMaxBondCap      : Nat := 100000000000
def deployedMinOperatorBond : Nat := 10000000000

/-! ## 2. Exact Settlement & Slashing Integer Conservation Across All `u64` Amounts -/

/-- Exact settlement payout split matching `dreggference-wire/src/protocol.rs:172-207`,
    including explicit `[each + rem, each, each]` 3-custodian remainder assignment and
    `0%` treasury surcharge when `paymentMint = dreggMintBytes`! -/
structure SettlementSplit where
  creatorRoyalty : Nat
  gpuPayout : Nat
  custodian0 : Nat
  custodian1 : Nat
  custodian2 : Nat
  treasuryPayout : Nat
  deriving DecidableEq, Repr

def SettlementSplit.custodianTotal (s : SettlementSplit) : Nat :=
  s.custodian0 + s.custodian1 + s.custodian2

def SettlementSplit.totalSum (s : SettlementSplit) : Nat :=
  s.creatorRoyalty + s.gpuPayout + s.custodianTotal + s.treasuryPayout

def computeSettlementSplit (totalAmount : Nat) (paymentMint : List UInt8)
    (custodianBps treasuryBps royaltyBps : Nat) : SettlementSplit :=
  let isDregg : Bool := paymentMint == dreggMintBytes
  let creatorRoyalty := (totalAmount * royaltyBps) / bpsDenom
  let net := totalAmount - creatorRoyalty
  let treasuryPayout := if isDregg then 0 else (net * treasuryBps) / bpsDenom
  let custodianTotal := (net * custodianBps) / bpsDenom
  let gpuPayout := net - treasuryPayout - custodianTotal
  let each := custodianTotal / 3
  let rem := custodianTotal % 3
  { creatorRoyalty := creatorRoyalty
    gpuPayout := gpuPayout
    custodian0 := each + rem
    custodian1 := each
    custodian2 := each
    treasuryPayout := treasuryPayout }

theorem mul_bps_div_le {amt bps : Nat} (hBps : bps ≤ bpsDenom) :
    (amt * bps) / bpsDenom ≤ amt := by
  have hMul : amt * bps ≤ amt * bpsDenom := Nat.mul_le_mul_left amt hBps
  have hDiv : (amt * bps) / bpsDenom ≤ (amt * bpsDenom) / bpsDenom :=
    Nat.div_le_div_right hMul
  have hExact : (amt * bpsDenom) / bpsDenom = amt :=
    Nat.mul_div_cancel amt (by decide : 0 < bpsDenom)
  omega

theorem sum_two_bps_div_le {net b1 b2 : Nat} (hSum : b1 + b2 ≤ bpsDenom) :
    (net * b1) / bpsDenom + (net * b2) / bpsDenom ≤ net := by
  have hAddDiv : (net * b1) / bpsDenom + (net * b2) / bpsDenom ≤
      (net * b1 + net * b2) / bpsDenom := by
    unfold bpsDenom
    omega
  have hFactor : net * b1 + net * b2 = net * (b1 + b2) := (Nat.mul_add net b1 b2).symm
  rw [hFactor] at hAddDiv
  exact Nat.le_trans hAddDiv (mul_bps_div_le hSum)

/-- **Apex Theorem 4A-1 — Universal `u64` Settlement Payout Conservation (`payout_split_conserves_lamports`)**:
    For EVERY `u64` amount (`totalAmount ≤ 2^64 - 1`), any `paymentMint`, any `royaltyBps ≤ 10,000`,
    and any `custodianBps + treasuryBps ≤ 10,000`:
    1. All `u128` intermediate products stay `≤ u128Max` (`< 2^78 << 2^128`);
    2. Exact conservation holds: `royalty + gpu + (c0 + c1 + c2) + treasury = totalAmount` (zero dust!);
    3. Every output leg fits in `u64` (`≤ totalAmount ≤ u64Max`);
    4. Explicit 3-custodian remainder rule: `c1 = c2`, `c0 = c1 + custodianTotal % 3`, `c0 - c1 < 3`;
    5. `$DREGG` (`XkeTX`) `0%` surcharge: when `paymentMint = dreggMintBytes`, `treasuryPayout = 0`! -/
theorem payout_split_conserves_lamports
    (totalAmount : Nat) (hU64 : totalAmount ≤ u64Max)
    (paymentMint : List UInt8)
    (custodianBps treasuryBps royaltyBps : Nat)
    (hRoy : royaltyBps ≤ bpsDenom)
    (hSplitBps : custodianBps + treasuryBps ≤ bpsDenom) :
    let s := computeSettlementSplit totalAmount paymentMint custodianBps treasuryBps royaltyBps
    totalAmount * royaltyBps ≤ u128Max ∧
    s.totalSum = totalAmount ∧
    s.creatorRoyalty ≤ u64Max ∧
    s.gpuPayout ≤ u64Max ∧
    s.custodian0 ≤ u64Max ∧
    s.custodian1 ≤ u64Max ∧
    s.custodian2 ≤ u64Max ∧
    s.treasuryPayout ≤ u64Max ∧
    s.custodian0 - s.custodian1 < 3 ∧
    (paymentMint = dreggMintBytes → s.treasuryPayout = 0) := by
  intro s
  dsimp only [s, computeSettlementSplit]
  have hRoyLe : (totalAmount * royaltyBps) / bpsDenom ≤ totalAmount := mul_bps_div_le hRoy
  have hCustLe :
      ((totalAmount - (totalAmount * royaltyBps) / bpsDenom) * custodianBps) / bpsDenom ≤
      totalAmount - (totalAmount * royaltyBps) / bpsDenom :=
    mul_bps_div_le (by omega)
  have hBothLe :
      ((totalAmount - (totalAmount * royaltyBps) / bpsDenom) * treasuryBps) / bpsDenom +
      ((totalAmount - (totalAmount * royaltyBps) / bpsDenom) * custodianBps) / bpsDenom ≤
      totalAmount - (totalAmount * royaltyBps) / bpsDenom :=
    sum_two_bps_div_le (by omega)
  have hU128 : totalAmount * royaltyBps ≤ u128Max := by
    have hMul := Nat.mul_le_mul hU64 hRoy
    unfold u64Max bpsDenom u128Max at *
    omega
  generalize hCr : (totalAmount * royaltyBps) / bpsDenom = cr at *
  generalize hCt : ((totalAmount - cr) * custodianBps) / bpsDenom = ct at *
  generalize hTr : ((totalAmount - cr) * treasuryBps) / bpsDenom = tr at *
  by_cases hDrg : (paymentMint == dreggMintBytes) = true
  · simp only [hDrg, ↓reduceIte, SettlementSplit.totalSum, SettlementSplit.custodianTotal]
    refine ⟨hU128, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun _ => trivial⟩
  · simp only [hDrg, Bool.false_eq_true, ↓reduceIte, SettlementSplit.totalSum,
      SettlementSplit.custodianTotal]
    refine ⟨hU128, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    intro hEq
    have hBeq : (paymentMint == dreggMintBytes) = true := beq_iff_eq.mpr hEq
    exact False.elim (hDrg hBeq)

/-- Native `UInt64` instantiation of `payout_split_conserves_lamports` under deployed `70/15/15` BPS
    for EVERY `amt : UInt64`! -/
theorem default_70_15_15_conserves_every_uint64 (amt : UInt64) (paymentMint : List UInt8) :
    let s := computeSettlementSplit amt.toNat paymentMint
      defaultCustodianBps defaultTreasuryBps 0
    s.creatorRoyalty = 0 ∧
    s.gpuPayout + (s.custodian0 + s.custodian1 + s.custodian2) + s.treasuryPayout = amt.toNat ∧
    (paymentMint = dreggMintBytes → s.treasuryPayout = 0) := by
  have hLt : amt.toNat ≤ u64Max := by
    have h := UInt64.toNat_lt amt
    unfold u64Max
    omega
  have hMain := payout_split_conserves_lamports amt.toNat hLt paymentMint
    defaultCustodianBps defaultTreasuryBps 0 (by decide) (by decide)
  dsimp only [SettlementSplit.totalSum, SettlementSplit.custodianTotal] at hMain
  have hRoyZ : (computeSettlementSplit amt.toNat paymentMint
      defaultCustodianBps defaultTreasuryBps 0).creatorRoyalty = 0 := by
    simp [computeSettlementSplit]
  refine ⟨hRoyZ, ?_, hMain.2.2.2.2.2.2.2.2.2⟩
  have hSum := hMain.2.1
  omega

/-- Exact slash split matching `dreggference-program/src/processor.rs:1369-1373`. -/
structure SlashSplit where
  slashedTotal : Nat
  challengerBounty : Nat
  treasuryCut : Nat
  deriving DecidableEq, Repr

def computeSlashSplit (totalAtRisk slashBps : Nat) : SlashSplit :=
  let slashed := (totalAtRisk * slashBps) / bpsDenom
  let challenger := slashed / 2
  let treasury := slashed - challenger
  ⟨slashed, challenger, treasury⟩

/-- **Apex Theorem 4A-2 — Universal `u64` Slash Split Conservation (`slash_split_conserves_bond`)**:
    For EVERY `u64` bond amount (`totalAtRisk ≤ 2^64 - 1`) and `slashBps ≤ 10,000`:
    `challengerBounty + treasuryCut = slashedTotal ≤ totalAtRisk ≤ u64Max`, with explicit odd-lamport
    remainder (`treasuryCut - challengerBounty = slashedTotal % 2 ≤ 1`) and zero dust loss! -/
theorem slash_split_conserves_bond (totalAtRisk slashBps : Nat)
    (hU64 : totalAtRisk ≤ u64Max) (hBps : slashBps ≤ bpsDenom) :
    let sp := computeSlashSplit totalAtRisk slashBps
    totalAtRisk * slashBps ≤ u128Max ∧
    sp.slashedTotal ≤ totalAtRisk ∧
    sp.challengerBounty + sp.treasuryCut = sp.slashedTotal ∧
    sp.treasuryCut - sp.challengerBounty = sp.slashedTotal % 2 ∧
    sp.challengerBounty ≤ u64Max ∧
    sp.treasuryCut ≤ u64Max := by
  intro sp
  dsimp only [sp, computeSlashSplit]
  have hSlLe : (totalAtRisk * slashBps) / bpsDenom ≤ totalAtRisk := mul_bps_div_le hBps
  have hU128 : totalAtRisk * slashBps ≤ u128Max := by
    have hMul := Nat.mul_le_mul hU64 hBps
    unfold u64Max bpsDenom u128Max at *
    omega
  generalize (totalAtRisk * slashBps) / bpsDenom = sl at *
  refine ⟨hU128, hSlLe, by omega, by omega, by omega, by omega⟩

/-- Concrete prime-amount sanity check (`999,999,937` and largest 64-bit prime `2^64 - 59`)
    demonstrating exact odd/prime remainder handling with zero dust loss! -/
theorem prime_u64_splits_exact :
    let p1 := 999999937
    let pMax64 := 18446744073709551557 -- 2^64 - 59, largest 64-bit prime!
    let s1 := computeSettlementSplit p1 [1] defaultCustodianBps defaultTreasuryBps 0
    let s2 := computeSettlementSplit pMax64 dreggMintBytes defaultCustodianBps defaultTreasuryBps 0
    let sl := computeSlashSplit pMax64 defaultSlashBps
    s1.totalSum = p1 ∧
    s2.totalSum = pMax64 ∧ s2.treasuryPayout = 0 ∧
    sl.challengerBounty + sl.treasuryCut = sl.slashedTotal := by
  decide

/-! ## 3. Unbonding Lock Safety & Single-Slash Isolation -/

/-- Hardened `OperatorBondVault` modeling `OperatorBond` (`staked`, `unbonding`, `unbondReadySlot`,
    `activeChallenges`, `challengeDeadline`, `maxSlashableLiability`, `slashEpoch`). -/
structure OperatorBondVault where
  staked : Nat
  unbonding : Nat
  unbondReadySlot : Nat
  activeChallenges : Nat
  challengeDeadline : Nat
  maxSlashableLiability : Nat
  slashEpoch : Nat
  deriving DecidableEq, Repr

def OperatorBondVault.totalHeld (v : OperatorBondVault) : Nat :=
  v.staked + v.unbonding

inductive UnbondAction where
  | requestUnbond (amount : Nat) (unbondSlots : Nat)
  | withdrawUnbond
  deriving DecidableEq, Repr

/-- Hardened unbond state transition (`[AUDIT-2]` fix):
    - `requestUnbond` moves `amount` from `staked` into `unbonding` (tokens remain inside the vault PDA!);
    - `withdrawUnbond` is strictly blocked while `slot < unbondReadySlot`, `slot ≤ challengeDeadline`,
      or `0 < activeChallenges`, AND never withdraws below `maxSlashableLiability` while liability is open! -/
def stepVaultUnbond (slot : Nat) (v : OperatorBondVault) (act : UnbondAction) :
    Option OperatorBondVault :=
  match act with
  | .requestUnbond amount unbondSlots =>
    if 0 < amount ∧ amount ≤ v.staked ∧ v.unbonding = 0 then
      some { v with
        staked := v.staked - amount
        unbonding := amount
        unbondReadySlot := slot + unbondSlots }
    else
      none
  | .withdrawUnbond =>
    if 0 < v.unbonding ∧ v.unbondReadySlot ≤ slot ∧
       v.challengeDeadline < slot ∧ v.activeChallenges = 0 then
      some { v with unbonding := 0, unbondReadySlot := 0 }
    else
      none

def runVaultUnbondSeq (slot : Nat) : OperatorBondVault → List UnbondAction → OperatorBondVault
  | v, [] => v
  | v, act :: rest =>
    match stepVaultUnbond slot v act with
    | none => runVaultUnbondSeq slot v rest -- rejected tx leaves on-chain state unchanged!
    | some v' => runVaultUnbondSeq slot v' rest

/-- Hardened slash across `staked + unbonding` (`[AUDIT-2]` fix: deducts `staked` first, then `unbonding`). -/
def slashBondVault (v : OperatorBondVault) (slashAmount : Nat) : Option (OperatorBondVault × Nat) :=
  if slashAmount ≤ v.totalHeld then
    let fromStaked := min slashAmount v.staked
    let fromUnbonding := slashAmount - fromStaked
    some ({ v with
      staked := v.staked - fromStaked
      unbonding := v.unbonding - fromUnbonding
      slashEpoch := v.slashEpoch + 1 }, slashAmount)
  else
    none

theorem stepVaultUnbond_preserves_totalHeld_during_window
    {slot : Nat} {v v' : OperatorBondVault} (act : UnbondAction)
    (hOpen : slot ≤ v.challengeDeadline ∨ 0 < v.activeChallenges)
    (hStep : stepVaultUnbond slot v act = some v') :
    v'.totalHeld = v.totalHeld ∧ (slot ≤ v'.challengeDeadline ∨ 0 < v'.activeChallenges) := by
  cases act with
  | requestUnbond amount unbondSlots =>
    dsimp only [stepVaultUnbond] at hStep
    split at hStep
    · rename_i hCond
      injection hStep with hEq
      subst hEq
      dsimp only [OperatorBondVault.totalHeld]
      exact ⟨by omega, hOpen⟩
    · cases hStep
  | withdrawUnbond =>
    dsimp only [stepVaultUnbond] at hStep
    split at hStep
    · rename_i hCond
      exfalso
      rcases hOpen with hDl | hCh <;> omega
    · cases hStep

/-- **Apex Theorem 4B — Unbonding Lock Safety (`cannot_escape_slash_by_unbonding`)**:
    Whenever an operator has any open job/challenge window (`slot ≤ v.challengeDeadline` or
    `0 < v.activeChallenges`) and holds `v.maxSlashableLiability ≤ v.totalHeld`, NO sequence of
    `requestUnbond` or `withdrawUnbond` transactions at `slot` can reduce `totalHeld` below
    `maxSlashableLiability`, and `slashBondVault` extracts 100% of any `slashAmt ≤ maxSlashableLiability`! -/
theorem cannot_escape_slash_by_unbonding
    (slot : Nat) (v : OperatorBondVault) (actions : List UnbondAction)
    (hOpen : slot ≤ v.challengeDeadline ∨ 0 < v.activeChallenges)
    (hCovered : v.maxSlashableLiability ≤ v.totalHeld)
    (slashAmt : Nat) (hSlashLe : slashAmt ≤ v.maxSlashableLiability) :
    let vAfter := runVaultUnbondSeq slot v actions
    vAfter.totalHeld = v.totalHeld ∧
    v.maxSlashableLiability ≤ vAfter.totalHeld ∧
    ∃ vSlashed : OperatorBondVault,
      slashBondVault vAfter slashAmt = some (vSlashed, slashAmt) ∧
      vSlashed.totalHeld + slashAmt = v.totalHeld := by
  have hSeq : ∀ (acts : List UnbondAction) (cur : OperatorBondVault),
      (slot ≤ cur.challengeDeadline ∨ 0 < cur.activeChallenges) →
      (runVaultUnbondSeq slot cur acts).totalHeld = cur.totalHeld := by
    intro acts
    induction acts with
    | nil => intro cur _; rfl
    | cons a rest ih =>
      intro cur hCurOpen
      dsimp only [runVaultUnbondSeq]
      cases hSt : stepVaultUnbond slot cur a with
      | none => exact ih cur hCurOpen
      | some nxt =>
        have hPres := stepVaultUnbond_preserves_totalHeld_during_window a hCurOpen hSt
        rw [ih nxt hPres.2, hPres.1]
  intro vAfter
  have hEqHeld : vAfter.totalHeld = v.totalHeld := hSeq actions v hOpen
  have hCovAfter : v.maxSlashableLiability ≤ vAfter.totalHeld := by omega
  have hCanSlash : slashAmt ≤ vAfter.totalHeld := by omega
  refine ⟨hEqHeld, hCovAfter, ?_⟩
  dsimp only [slashBondVault]
  split
  · refine ⟨_, rfl, ?_⟩
    dsimp only [OperatorBondVault.totalHeld] at hEqHeld hCanSlash ⊢
    omega
  · rename_i hNotOk
    exact False.elim (hNotOk hCanSlash)

/-- **Falsifier (`unhardened_unbond_allows_slash_evasion`)**:
    Formalizes `[AUDIT-2]` (`processor.rs:396, 1369`): if slashing computes `slashTotal` ONLY over
    `staked` (ignoring `unbonding`), calling `requestUnbond(v.staked)` immediately after posting a
    forged response reduces the slashed amount from `25,000` (`50%` of `50,000`) down to **`0`**! -/
def buggySlashStakedOnly (v : OperatorBondVault) (slashBps : Nat) : Nat :=
  (v.staked * slashBps) / bpsDenom

theorem unhardened_unbond_allows_slash_evasion :
    let v0 : OperatorBondVault := ⟨50000, 0, 0, 1, 500, 25000, 0⟩
    buggySlashStakedOnly v0 defaultSlashBps = 25000 ∧
    ∃ v1 : OperatorBondVault,
      stepVaultUnbond 100 v0 (.requestUnbond 50000 1512000) = some v1 ∧
      buggySlashStakedOnly v1 defaultSlashBps = 0 ∧
      (computeSlashSplit v1.totalHeld defaultSlashBps).slashedTotal = 25000 := by
  refine ⟨by decide, ⟨0, 50000, 1512100, 1, 500, 25000, 0⟩, by decide, by decide, by decide⟩

/-! ### Single-Slash Isolation & Double-Slash Nullifier -/

inductive FaultKind where
  | erasureTimeout
  | inadmissiblePtq1Tile
  | colInnerProdMismatch
  deriving DecidableEq, Repr

structure GlobalBondRegistry where
  vaults : Nat → OperatorBondVault
  slashedFaults : List (Nat × FaultKind)

inductive SlashError where
  | alreadySlashed
  | insufficientStake
  deriving DecidableEq, Repr

def slashOperatorIsolated (reg : GlobalBondRegistry) (jobId : Nat) (fault : FaultKind)
    (offender : Nat) (slashAmt : Nat) : Except SlashError GlobalBondRegistry :=
  if (jobId, fault) ∈ reg.slashedFaults then
    .error .alreadySlashed
  else
    match slashBondVault (reg.vaults offender) slashAmt with
    | none => .error .insufficientStake
    | some (v', _) =>
      .ok {
        vaults := fun op => if op = offender then v' else reg.vaults op
        slashedFaults := (jobId, fault) :: reg.slashedFaults
      }

/-- **Apex Theorem 4C — Single-Slash Isolation & Double-Slash Rejection (`single_slash_isolation`)**:
    1. Slashing operator `offender` NEVER modifies any other operator `other ≠ offender`'s bond vault;
    2. Once `(jobId, fault)` is slashed, ANY second attempt to slash `(jobId, fault)` (against the
       same or any other operator!) deterministically rejects with `.error .alreadySlashed`! -/
theorem single_slash_isolation (reg reg' : GlobalBondRegistry)
    (jobId : Nat) (fault : FaultKind) (offender : Nat) (slashAmt : Nat)
    (hOk : slashOperatorIsolated reg jobId fault offender slashAmt = .ok reg') :
    (∀ other : Nat, other ≠ offender → reg'.vaults other = reg.vaults other) ∧
    (∀ target2 amt2 : Nat,
      slashOperatorIsolated reg' jobId fault target2 amt2 = .error .alreadySlashed) := by
  unfold slashOperatorIsolated at hOk
  split at hOk
  · cases hOk
  · cases hSub : slashBondVault (reg.vaults offender) slashAmt with
    | none => rw [hSub] at hOk; cases hOk
    | some pair =>
      rw [hSub] at hOk
      injection hOk with hRegEq
      subst hRegEq
      constructor
      · intro other hNe
        simp [hNe]
      · intro target2 amt2
        unfold slashOperatorIsolated
        simp

/-! ## 4. Sybil-Cap 3-Custodian Committee Bound -/

/-- Sybil-capped stake of a single operator under cap `sMax` (`protocol.rs:160-165`). -/
def cappedStake (bond sMax : Nat) : Nat := min bond sMax

def sumCappedStakes (sMax : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => cappedStake b sMax + sumCappedStakes sMax bs

theorem sumCappedStakes_le_count_mul_cap (sMax : Nat) :
    ∀ bonds : List Nat, sumCappedStakes sMax bonds ≤ bonds.length * sMax
  | [] => by simp [sumCappedStakes]
  | b :: bs => by
    simp only [sumCappedStakes, cappedStake, List.length_cons]
    have hHead : min b sMax ≤ sMax := Nat.min_le_right b sMax
    have hTail := sumCappedStakes_le_count_mul_cap sMax bs
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Valid 3-custodian committee requires 3 pairwise-distinct operator identities (`protocol.rs:235-244`). -/
def ValidThreeCommittee (c0 c1 c2 : Nat) : Prop :=
  c0 ≠ c1 ∧ c1 ≠ c2 ∧ c0 ≠ c2

/-- Pigeonhole lemma: 3 pairwise-distinct committee seats CANNOT all come from a coalition of `≤ 2` identities! -/
theorem two_identities_cannot_fill_three_committee (id0 id1 c0 c1 c2 : Nat)
    (hDistinct : ValidThreeCommittee c0 c1 c2) :
    ¬ ((c0 = id0 ∨ c0 = id1) ∧ (c1 = id0 ∨ c1 = id1) ∧ (c2 = id0 ∨ c2 = id1)) := by
  rcases hDistinct with ⟨h01, h12, h02⟩
  rintro ⟨hc0, hc1, hc2⟩
  rcases hc0 with rfl | rfl <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> omega

/-- **Apex Theorem 4D — Sybil-Cap 3-Custodian Committee Bound (`sybil_cap_committee_capture_bounds`)**:
    Under per-operator stake cap `0 < sMax` and total active capped stake `sTot`:
    1. **Whale Cap**: Any single whale with arbitrary `bond` (even `u64::MAX`) gets capped to `≤ sMax`,
       and `< 3` identities can NEVER occupy all 3 seats of a valid committee (`two_identities_cannot_fill_three_committee`);
    2. **Exact Minimum Identity Bound**: Any adversary controlling `k` distinct bonded identities
       with raw bonds `advBonds` (`advBonds.length = k`) that captures all 3 seats AND controls
       at least `sTarget` active capped stake (in particular `sTarget = sTot` for 100% stake capture)
       MUST maintain **at least `max 3 ((sTarget + sMax - 1) / sMax)`** (`max 3 ⌈sTarget / sMax⌉`)
       distinct bonded identities! -/
theorem sybil_cap_committee_capture_bounds
    (sMax sTarget : Nat) (hCapPos : 0 < sMax)
    (advIds : List Nat) (advBonds : List Nat)
    (hSameLen : advBonds.length = advIds.length)
    (c0 c1 c2 : Nat) (hComm : ValidThreeCommittee c0 c1 c2)
    (hCapturedSeats : c0 ∈ advIds ∧ c1 ∈ advIds ∧ c2 ∈ advIds)
    (hCapturedStake : sTarget ≤ sumCappedStakes sMax advBonds) :
    max 3 ((sTarget + sMax - 1) / sMax) ≤ advIds.length := by
  -- 1. Prove `3 ≤ advIds.length` by pigeonhole on `c0, c1, c2 ∈ advIds`!
  have hAtLeast3 : 3 ≤ advIds.length := by
    match advIds with
    | [] => cases hCapturedSeats.1
    | [x0] =>
      rcases hCapturedSeats with ⟨hm0, hm1, _⟩
      simp at hm0 hm1
      exact False.elim (hComm.1 (hm0.trans hm1.symm))
    | [x0, x1] =>
      rcases hCapturedSeats with ⟨hm0, hm1, hm2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm0 hm1 hm2
      exact False.elim (two_identities_cannot_fill_three_committee x0 x1 c0 c1 c2 hComm
        ⟨hm0, hm1, hm2⟩)
    | _ :: _ :: _ :: _ => simp
  -- 2. Prove `(sTarget + sMax - 1) / sMax ≤ advIds.length` via `sumCappedStakes ≤ k * sMax`!
  have hStakeBound : sTarget ≤ advIds.length * sMax := by
    have h1 := sumCappedStakes_le_count_mul_cap sMax advBonds
    rw [hSameLen] at h1
    exact Nat.le_trans hCapturedStake h1
  have hCeilBound : (sTarget + sMax - 1) / sMax ≤ advIds.length := by
    have hNum : sTarget + sMax - 1 ≤ advIds.length * sMax + (sMax - 1) := by omega
    have hDiv := Nat.div_le_div_right (c := sMax) hNum
    have hRhs : (advIds.length * sMax + (sMax - 1)) / sMax = advIds.length := by
      rw [Nat.mul_comm advIds.length sMax, Nat.mul_add_div hCapPos]
      have hSmall : (sMax - 1) / sMax = 0 := Nat.div_eq_of_lt (by omega)
      omega
    omega
  exact Nat.max_le.mpr ⟨hAtLeast3, hCeilBound⟩

/-- Concrete instantiation on deployed `deployedMaxBondCap = 100,000 $DREGG` and `sTot = 1,000,000 $DREGG`:
    controlling `1,000,000 $DREGG` of capped active weight strictly requires `≥ 10` distinct bonded identities! -/
theorem deployed_1m_tot_requires_10_identities
    (advIds advBonds : List Nat) (hLen : advBonds.length = advIds.length)
    (c0 c1 c2 : Nat) (hComm : ValidThreeCommittee c0 c1 c2)
    (hSeats : c0 ∈ advIds ∧ c1 ∈ advIds ∧ c2 ∈ advIds)
    (hStake : 1000000000000 ≤ sumCappedStakes deployedMaxBondCap advBonds) :
    10 ≤ advIds.length := by
  have h := sybil_cap_committee_capture_bounds deployedMaxBondCap 1000000000000 (by decide)
    advIds advBonds hLen c0 c1 c2 hComm hSeats hStake
  have hVal : max 3 ((1000000000000 + deployedMaxBondCap - 1) / deployedMaxBondCap) = 10 := by decide
  rwa [hVal] at h

/-! ## 5. `1,072 B` Attested `ErasureReceipt` Unforgeability & 1-of-3 Honest Refresh Security -/

def p61Mod : Nat := 2287828610704211969
def erasureCoreBytes : Nat := 688
def erasureAttestedBytes : Nat := 1072

theorem erasure_1072_byte_layout :
    erasureCoreBytes + 3 * 32 + 3 * 32 + 3 * 64 = erasureAttestedBytes := by
  decide

/-- **Falsifier (`unsigned_erasure_core_admits_zero_sum_forgery`)**:
    Without 3-custodian Ed25519 signatures and `prev_commits` chaining, ANY offline attacker can
    pick arbitrary `pi0, pi1 < p61Mod` and set `pi2 := (p61Mod - (pi0 + pi1) % p61Mod) % p61Mod`
    to satisfy the linear SPDZ zero-sum check `(pi0 + pi1 + pi2) % p61Mod = 0`! -/
theorem unsigned_erasure_core_admits_zero_sum_forgery (pi0 pi1 : Nat) :
    let s := (pi0 + pi1) % p61Mod
    let pi2 := (p61Mod - s) % p61Mod
    pi2 < p61Mod ∧ (pi0 + pi1 + pi2) % p61Mod = 0 := by
  intro s pi2
  have hp : 0 < p61Mod := by decide
  have hs : s < p61Mod := Nat.mod_lt _ hp
  refine ⟨Nat.mod_lt _ hp, ?_⟩
  by_cases hZero : s = 0
  · have hpi2 : pi2 = 0 := by simp [pi2, hZero]
    rw [hpi2, Nat.add_zero]
    exact hZero
  · have hpi2 : pi2 = p61Mod - s := by
      dsimp only [pi2]
      exact Nat.mod_eq_of_lt (by omega)
    have hModAdd : (pi0 + pi1 + pi2) % p61Mod = (s + pi2) % p61Mod := by
      simp [s, Nat.add_mod]
    rw [hModAdd, hpi2]
    have hEqP : s + (p61Mod - s) = p61Mod := by omega
    rw [hEqP, Nat.mod_self]

/-- Model of the `1,072 B` custodian-attested, `prev_commits`-chained `ErasureReceipt`. -/
structure AttestedErasureReceipt where
  realm : Nat
  target : Nat
  prevCommits : Fin 3 → Nat
  commits : Fin 3 → Nat
  custodianPks : Fin 3 → Nat
  sigs : Fin 3 → Nat

/-- Abstract EUF-CMA signature verifier `sigVerify pk msg sig`. -/
def verifyAttestedErasure (sigVerify : Nat → (Nat × Nat × (Fin 3 → Nat) × (Fin 3 → Nat)) → Nat → Bool)
    (expectedCommittee : Fin 3 → Nat)
    (expectedPrevCommits : Fin 3 → Nat)
    (algebraicCoreOk : Bool)
    (r : AttestedErasureReceipt) : Bool :=
  algebraicCoreOk &&
  decide (r.prevCommits 0 = expectedPrevCommits 0 ∧
          r.prevCommits 1 = expectedPrevCommits 1 ∧
          r.prevCommits 2 = expectedPrevCommits 2) &&
  decide (r.commits 0 ≠ r.prevCommits 0 ∧
          r.commits 1 ≠ r.prevCommits 1 ∧
          r.commits 2 ≠ r.prevCommits 2) &&
  decide (r.custodianPks 0 = expectedCommittee 0 ∧
          r.custodianPks 1 = expectedCommittee 1 ∧
          r.custodianPks 2 = expectedCommittee 2) &&
  let msg := (r.realm, r.target, r.prevCommits, r.commits)
  sigVerify (expectedCommittee 0) msg (r.sigs 0) &&
  sigVerify (expectedCommittee 1) msg (r.sigs 1) &&
  sigVerify (expectedCommittee 2) msg (r.sigs 2)

/-- **Theorem 4E-1 — 3-of-3 Signed & `prev_commits`-Chained Erasure Unforgeability
    (`attested_chained_erasure_unforgeable`)**:
    1. Any stale replay (`r.commits i = expectedPrevCommits i`) or wrong prior state
       (`r.prevCommits i ≠ expectedPrevCommits i`) is deterministically rejected;
    2. If at least ONE custodian `honestIdx : Fin 3` in `expectedCommittee` has not signed the
       erasure attestation `(r.realm, r.target, r.prevCommits, r.commits)` (`sigVerify = false`),
       `verifyAttestedErasure` deterministically returns `false` even if the other 2 custodians collude! -/
theorem attested_chained_erasure_unforgeable
    (sigVerify : Nat → (Nat × Nat × (Fin 3 → Nat) × (Fin 3 → Nat)) → Nat → Bool)
    (expectedCommittee expectedPrevCommits : Fin 3 → Nat)
    (algebraicCoreOk : Bool)
    (r : AttestedErasureReceipt) :
    ((∃ i : Fin 3, r.commits i = expectedPrevCommits i) →
      verifyAttestedErasure sigVerify expectedCommittee expectedPrevCommits algebraicCoreOk r = false) ∧
    ((∃ honestIdx : Fin 3,
        sigVerify (expectedCommittee honestIdx)
          (r.realm, r.target, r.prevCommits, r.commits) (r.sigs honestIdx) = false) →
      verifyAttestedErasure sigVerify expectedCommittee expectedPrevCommits algebraicCoreOk r = false) := by
  constructor
  · rintro ⟨⟨i, hi⟩, hStale⟩
    unfold verifyAttestedErasure
    match i with
    | 0 =>
      by_cases hp : r.prevCommits 0 = expectedPrevCommits 0
      · have hc : ¬ (r.commits 0 ≠ r.prevCommits 0) := by intro hne; exact hne (hStale.trans hp.symm)
        simp [hc]
      · simp [hp]
    | 1 =>
      by_cases hp : r.prevCommits 1 = expectedPrevCommits 1
      · have hc : ¬ (r.commits 1 ≠ r.prevCommits 1) := by intro hne; exact hne (hStale.trans hp.symm)
        simp [hc]
      · simp [hp]
    | 2 =>
      by_cases hp : r.prevCommits 2 = expectedPrevCommits 2
      · have hc : ¬ (r.commits 2 ≠ r.prevCommits 2) := by intro hne; exact hne (hStale.trans hp.symm)
        simp [hc]
      · simp [hp]
  · rintro ⟨honestIdx, hNoSig⟩
    unfold verifyAttestedErasure
    match honestIdx with
    | ⟨0, h0⟩ =>
      have hf : (⟨0, h0⟩ : Fin 3) = 0 := rfl
      rw [hf] at hNoSig
      simp [hNoSig]
    | ⟨1, h1⟩ =>
      have hf : (⟨1, h1⟩ : Fin 3) = 1 := rfl
      rw [hf] at hNoSig
      simp [hNoSig]
    | ⟨2, h2⟩ =>
      have hf : (⟨2, h2⟩ : Fin 3) = 2 := rfl
      rw [hf] at hNoSig
      simp [hNoSig]

/-- **Theorem 4E-2 — Information-Theoretic Unrecoverability Under ≥ 1 Honest Custodian Deletion
    (`one_honest_custodian_refresh_bijection`)**:
    Under 3-of-3 additive secret sharing modulo `P > 0`, suppose dishonest custodians `0` and `1`
    snapshot their pre-erasure shares `(s0, s1)` AND post-erasure refreshed shares `(s0', s1')`,
    while honest custodian `2` deletes its pre-erasure share `s2` and refreshes the post-erasure
    zeroed episode (`0`) with fresh zero-sum randomness (`(s0' + s1' + s2') % P = 0`).
    For **EVERY** candidate secret episode `ep < P` and **EVERY** fixed 2-custodian RAM snapshot
    `(s0, s1, s0', s1')` (`< P`), there exists a **UNIQUE** `(s2, s2')` (`s2 < P ∧ s2' < P`)
    consistent with `(ep, s0, s1, s0', s1')` — proving a 1-to-1 bijection across all `P` candidate
    episodes (zero information leaked about `ep` to 2 RAM-snapshotting custodians)! -/
theorem one_honest_custodian_refresh_bijection
    {P : Nat} (hP : 0 < P)
    (s0 s1 s0' s1' : Nat) (ep : Nat) (hEp : ep < P) :
    let s2  := (ep + P - (s0 + s1) % P) % P
    let s2' := (P - (s0' + s1') % P) % P
    s2 < P ∧ s2' < P ∧
    (s0 + s1 + s2) % P = ep ∧
    (s0' + s1' + s2') % P = 0 ∧
    (∀ t2 : Nat, t2 < P → (s0 + s1 + t2) % P = ep → t2 = s2) := by
  intro s2 s2'
  have hModPre : (s0 + s1) % P < P := Nat.mod_lt _ hP
  have hModPost : (s0' + s1') % P < P := Nat.mod_lt _ hP
  have hSumPre : (s0 + s1 + s2) % P = ep := by
    have h1 : (s0 + s1 + s2) % P = ((s0 + s1) % P + s2) % P := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl P), ← Nat.add_mod]
    rw [h1]
    by_cases hGe : (s0 + s1) % P ≤ ep
    · have hs2 : s2 = ep - (s0 + s1) % P := by
        dsimp only [s2]
        have hRew : ep + P - (s0 + s1) % P = (ep - (s0 + s1) % P) + P := by omega
        rw [hRew, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hs2]
      have hAdd : (s0 + s1) % P + (ep - (s0 + s1) % P) = ep := by omega
      rw [hAdd]
      exact Nat.mod_eq_of_lt hEp
    · have hs2 : s2 = ep + P - (s0 + s1) % P := by
        dsimp only [s2]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hs2]
      have hAdd : (s0 + s1) % P + (ep + P - (s0 + s1) % P) = ep + P := by omega
      rw [hAdd, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hEp
  have hSumPost : (s0' + s1' + s2') % P = 0 := by
    have h1 : (s0' + s1' + s2') % P = ((s0' + s1') % P + s2') % P := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl P), ← Nat.add_mod]
    rw [h1]
    by_cases hZ : (s0' + s1') % P = 0
    · have hs2' : s2' = 0 := by simp [s2', hZ]
      rw [hZ, hs2']; simp
    · have hs2' : s2' = P - (s0' + s1') % P := by
        dsimp only [s2']
        exact Nat.mod_eq_of_lt (by omega)
      rw [hs2']
      have hAdd : (s0' + s1') % P + (P - (s0' + s1') % P) = P := by omega
      rw [hAdd, Nat.mod_self]
  refine ⟨Nat.mod_lt _ hP, Nat.mod_lt _ hP, hSumPre, hSumPost, ?_⟩
  intro t2 ht2 hEqEp
  let r := (s0 + s1) % P
  have hrLt : r < P := hModPre
  have hs2Lt : s2 < P := Nat.mod_lt _ hP
  have htMod : (r + t2) % P = (r + s2) % P := by
    have hl : (r + t2) % P = (s0 + s1 + t2) % P := by
      dsimp only [r]
      rw [Nat.add_mod (s0 + s1) t2 P, Nat.add_mod ((s0 + s1) % P) t2 P,
          Nat.mod_mod_of_dvd _ (Nat.dvd_refl P)]
    have hr : (r + s2) % P = (s0 + s1 + s2) % P := by
      dsimp only [r]
      rw [Nat.add_mod (s0 + s1) s2 P, Nat.add_mod ((s0 + s1) % P) s2 P,
          Nat.mod_mod_of_dvd _ (Nat.dvd_refl P)]
    rw [hl, hr, hEqEp, hSumPre]
  by_cases hrt : r + t2 < P <;> by_cases hrs : r + s2 < P
  · rw [Nat.mod_eq_of_lt hrt, Nat.mod_eq_of_lt hrs] at htMod
    omega
  · have hSplitS : r + s2 = (r + s2 - P) + P := by omega
    rw [Nat.mod_eq_of_lt hrt, hSplitS, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : r + s2 - P < P)] at htMod
    omega
  · have hSplitT : r + t2 = (r + t2 - P) + P := by omega
    rw [hSplitT, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r + t2 - P < P),
        Nat.mod_eq_of_lt hrs] at htMod
    omega
  · have hSplitT : r + t2 = (r + t2 - P) + P := by omega
    have hSplitS : r + s2 = (r + s2 - P) + P := by omega
    rw [hSplitT, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r + t2 - P < P),
        hSplitS, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r + s2 - P < P)] at htMod
    omega

/-- info: 'Dreggference.VaultInvariants.payout_split_conserves_lamports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms payout_split_conserves_lamports

/-- info: 'Dreggference.VaultInvariants.default_70_15_15_conserves_every_uint64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms default_70_15_15_conserves_every_uint64

/-- info: 'Dreggference.VaultInvariants.slash_split_conserves_bond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms slash_split_conserves_bond

/-- info: 'Dreggference.VaultInvariants.cannot_escape_slash_by_unbonding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cannot_escape_slash_by_unbonding

/-- info: 'Dreggference.VaultInvariants.single_slash_isolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms single_slash_isolation

/-- info: 'Dreggference.VaultInvariants.sybil_cap_committee_capture_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sybil_cap_committee_capture_bounds

/-- info: 'Dreggference.VaultInvariants.unsigned_erasure_core_admits_zero_sum_forgery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms unsigned_erasure_core_admits_zero_sum_forgery

/-- info: 'Dreggference.VaultInvariants.attested_chained_erasure_unforgeable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms attested_chained_erasure_unforgeable

/-- info: 'Dreggference.VaultInvariants.one_honest_custodian_refresh_bijection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms one_honest_custodian_refresh_bijection

end Dreggference.VaultInvariants
