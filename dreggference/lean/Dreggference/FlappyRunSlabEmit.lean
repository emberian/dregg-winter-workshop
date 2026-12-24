import Dsig.Compiler.SlabDsl
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dreggference.FlappyRunSlabEmit` — Single-Source Law #1 `SLBC` Run-Attestation & Bounty Circuit

Authoritative single-source Lean 4 `SlabDsl` specification and `.slbc` emitter for Flappy DREGGon
post-quantum `MicroVoleith` run proofs (`dreggference/flappy-dreggon/wasm/descriptors/flappy_run_v1.slbc`).

**What it attests is a statement and not a flight.** `finalScore`, `ticks`, `crystals`, `clearedFlag` and `inputTapeCommit` are inputs of the prover, tied to its secret and to each
other by the hashes and guards below. No constraint relates them to the game's physics, so whoever pays by a proof replays the tape.

Replaces the legacy handwritten 303-row Rust circuit (`run_seal_word_system`) and closes `FD-01`,
`FD-06`, `FD-09`, `FD-10`, and `FUNGUS-03`:

1. **Full-Width Public Statement (`35` `u64` public words, zero truncation):**
   - `0..4`:   `dungeonRoot` (`DungeonMerkleRoot`, 32 B)
   - `4..8`:   `inputTapeCommit` (32 B)
   - `8..12`:  `causalVoleRoot` (32 B verified causal VOLE root, now bound inside the circuit!)
   - `12..16`: `bountyAppTag` (`DRGPOOL5` `ShieldedCoReceiptTerms::app_tag()`, 32 B)
   - `16..20`: `winnerOwnerRoot` (`DRGPOOL5` shielded winner `owner_root`, 32 B)
   - `20..24`: `proverPkCommit` (`TurboSHAKE256("FDPK001" || proverSecret || dungeonRoot)`, 32 B)
   - `24..28`: `attestationDigest` (32 B two-block chained `TurboSHAKE256` run attestation)
   - `28`:     `finalScore` (full `u64`)
   - `29`:     `ticks` (full `u64`, zero 32-bit truncation)
   - `30`:     `crystalsPortals` (`crystals | (portals << 32)`, full `u32` each)
   - `31`:     `bountyAmount` (full `u64` micro-DRG)
   - `32`:     `clearedFlag` (`∈ {0, 1}`)
   - `33`:     `bountyEnabled` (`∈ {0, 1}`)
   - `34`:     `bountyClaimable` (`= clearedFlag &&& bountyEnabled`)
2. **Three Single-Block `TurboSHAKE256` (`Keccak-p[1600, 12]`, `domain = 0x1F`) Commitments:**
   - `proverPkCommit = TurboSHAKE256("FDPK001" || proverSecret || dungeonRoot)` (71 B ≤ 135 B)
   - `h1 = TurboSHAKE256("FDRUN1A" || proverSecret || dungeonRoot || inputTapeCommit || causalVoleRoot)` (135 B)
   - `attestationDigest = TurboSHAKE256("FDRUN1B" || h1 || bountyAppTag || winnerOwnerRoot || finalScore || ticks || crystalsPortals || bountyAmount)` (135 B)
3. **In-Circuit Policy & Non-Degeneracy Guards:**
   - `clearedFlag ∈ {0, 1}`, `bountyEnabled ∈ {0, 1}`, `bountyClaimable = clearedFlag &&& bountyEnabled`
   - `bountyEnabled = 1 → bountyAmount ≠ 0` (rejects zero-amount enabled bounties)
   - `clearedFlag = 1 → ticks ≠ 0` (rejects zero-tick cleared claims)
-/

namespace Dreggference.FlappyRunSlabEmit

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl

set_option autoImplicit false

/-- Domain prefixes (7 ASCII bytes each -> `7 + 16 * 8 = 135 B`, exact 1-block `TurboSHAKE256`!). -/
def pfxProverPk : List UInt8 := "FDPK001".toUTF8.toList
def pfxStage1 : List UInt8 := "FDRUN1A".toUTF8.toList
def pfxStage2 : List UInt8 := "FDRUN1B".toUTF8.toList
def domainTs256 : UInt8 := 0x1F

/-- Structured wire handles for the Flappy DREGGon run-attestation `SlabDsl` circuit. -/
structure FlappyRunHandles where
  dungeonRoot : WVec 4
  inputTapeCommit : WVec 4
  causalVoleRoot : WVec 4
  bountyAppTag : WVec 4
  winnerOwnerRoot : WVec 4
  proverPkCommit : WVec 4
  attestationDigest : WVec 4
  finalScore : WWord
  ticks : WWord
  crystalsPortals : WWord
  bountyAmount : WWord
  clearedFlag : WWord
  bountyEnabled : WWord
  bountyClaimable : WWord
  proverSecret : WVec 4

/-- Helper: concatenate two `WVec`s with exact length addition. -/
def wvecAppend {m n : Nat} (a : WVec m) (b : WVec n) : WVec (m + n) :=
  ⟨a.words ++ b.words, by simp [a.len_eq, b.len_eq]⟩

@[simp] theorem wvecAppend_vals {m n : Nat} (a : WVec m) (b : WVec n) (w : Nat → BitVec 64) :
    (wvecAppend a b).vals w = a.vals w ++ b.vals w := by
  simp [wvecAppend, WVec.vals]

/-- Helper: build a 4-word `WVec 4` from 4 individual `WWord`s. -/
def wvec4 (a b c d : WWord) : WVec 4 :=
  ⟨[a, b, c, d], rfl⟩

@[simp] theorem wvec4_vals (a b c d : WWord) (w : Nat → BitVec 64) :
    (wvec4 a b c d).vals w = [a.val w, b.val w, c.val w, d.val w] := rfl

/-- Exact 1-bit flag constraint `x &&& (x ^^^ 1#64) = 0#64` forcing `x ∈ {0#64, 1#64}`. -/
def assertBit01W (x : WWord) : SlabM Unit :=
  emitRow ⟨x.lin, x.lin.xor (SlabLin.const 1#64), SlabLin.zero⟩

@[simp] theorem assertBit01W_pubIoRev (x : WWord) (s : SlabSt) :
    ((assertBit01W x).run s).2.pubIoRev = s.pubIoRev := rfl

private theorem bv64_bit01_of_and_xor_one (v : BitVec 64)
    (h : v &&& (v ^^^ 1#64) = 0#64) : v = 0#64 ∨ v = 1#64 := by
  by_cases h0 : v.getLsbD 0 = true
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => simpa using h0
    | succ k =>
      have hb := congrArg (fun z : BitVec 64 => z.getLsbD (k + 1)) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb
      have h1k : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
        simp only [BitVec.getLsbD_ofNat]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
        simp [hdiv]
      rw [h1k, Bool.xor_false, Bool.and_self] at hb
      rw [hb, h1k]
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero =>
      cases hv0 : v.getLsbD 0
      · rfl
      · exact absurd hv0 h0
    | succ k =>
      have hb := congrArg (fun z : BitVec 64 => z.getLsbD (k + 1)) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb
      have h1k : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
        simp only [BitVec.getLsbD_ofNat]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
        simp [hdiv]
      rw [h1k, Bool.xor_false, Bool.and_self] at hb
      simpa using hb

theorem assertBit01W_sound (w : Nat → BitVec 64) (x : WWord) :
    SlabSound w (assertBit01W x) (fun _ => x.val w = 0#64 ∨ x.val w = 1#64) := by
  refine (emitRow_sound w _).weaken fun _ h => ?_
  rw [andZero_sat_iff, eval_xor, WWord.eval_lin, eval_const] at h
  exact bv64_bit01_of_and_xor_one (x.val w) h

/-- Constrain `flag = 1#64 → target ≠ 0#64` using `isNonZeroMaskW target` and 1 AND row. -/
def assertIfFlagThenNonZeroW (flag target : WWord) : SlabM Unit := do
  let nzMask ← isNonZeroMaskW target
  emitRow ⟨flag.lin, nzMask.lin.not, SlabLin.zero⟩

@[simp] theorem assertIfFlagThenNonZeroW_pubIoRev (flag target : WWord) (s : SlabSt) :
    ((assertIfFlagThenNonZeroW flag target).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertIfFlagThenNonZeroW_sound (w : Nat → BitVec 64) (flag target : WWord) :
    SlabSound w (assertIfFlagThenNonZeroW flag target)
      (fun _ => flag.val w = 1#64 → target.val w ≠ 0#64) := by
  unfold assertIfFlagThenNonZeroW
  apply (isNonZeroMaskW_sound w target).step; intro nzMask hNz
  refine (emitRow_sound w _).weaken fun _ hRow hFlag => ?_
  rw [andZero_sat_iff, eval_not, WWord.eval_lin, WWord.eval_lin, hFlag, hNz] at hRow
  intro hZero
  rw [hZero] at hRow
  simp only [↓reduceIte, BitVec.not_zero] at hRow
  have hBad : (1#64 : BitVec 64) &&& BitVec.allOnes 64 = 1#64 := by decide
  rw [hBad] at hRow
  exact absurd hRow (by decide)

/-- Allocate the 35 public I/O handles of the Flappy DREGGon run-attestation circuit. -/
def allocFlappyPub : SlabM (WVec 4 × WVec 4 × WVec 4 × WVec 4 × WVec 4 × WVec 4 × WVec 4 ×
    WWord × WWord × WWord × WWord × WWord × WWord × WWord) := do
  let dungeonRoot ← allocPubVec 4
  let inputTapeCommit ← allocPubVec 4
  let causalVoleRoot ← allocPubVec 4
  let bountyAppTag ← allocPubVec 4
  let winnerOwnerRoot ← allocPubVec 4
  let proverPkCommit ← allocPubVec 4
  let attestationDigest ← allocPubVec 4
  let finalScore ← allocPubWord
  let ticks ← allocPubWord
  let crystalsPortals ← allocPubWord
  let bountyAmount ← allocPubWord
  let clearedFlag ← allocPubWord
  let bountyEnabled ← allocPubWord
  let bountyClaimable ← allocPubWord
  return (dungeonRoot, inputTapeCommit, causalVoleRoot, bountyAppTag, winnerOwnerRoot,
    proverPkCommit, attestationDigest, finalScore, ticks, crystalsPortals, bountyAmount,
    clearedFlag, bountyEnabled, bountyClaimable)

/-- Public I/O projection matching the exact 35-word order of `allocFlappyPub`. -/
def flappyPubWordsVal (w : Nat → BitVec 64) (h : FlappyRunHandles) : List (BitVec 64) :=
  h.dungeonRoot.vals w ++ h.inputTapeCommit.vals w ++ h.causalVoleRoot.vals w ++
  h.bountyAppTag.vals w ++ h.winnerOwnerRoot.vals w ++ h.proverPkCommit.vals w ++
  h.attestationDigest.vals w ++
  [ h.finalScore.val w, h.ticks.val w, h.crystalsPortals.val w, h.bountyAmount.val w,
    h.clearedFlag.val w, h.bountyEnabled.val w, h.bountyClaimable.val w ]

/-- Complete single-source `SlabDsl` builder for the Flappy DREGGon post-quantum run attestation
and `DRGPOOL5` bounty policy circuit. -/
def flappyRunBuilder : SlabM FlappyRunHandles := do
  let (dungeonRoot, inputTapeCommit, causalVoleRoot, bountyAppTag, winnerOwnerRoot,
    proverPkCommit, attestationDigest, finalScore, ticks, crystalsPortals, bountyAmount,
    clearedFlag, bountyEnabled, bountyClaimable) ← allocFlappyPub
  let proverSecret ← allocPrivVec 4
  -- 1. Policy flags & non-degeneracy checks
  assertBit01W clearedFlag
  assertBit01W bountyEnabled
  emitRow ⟨clearedFlag.lin, bountyEnabled.lin, bountyClaimable.lin⟩
  assertIfFlagThenNonZeroW bountyEnabled bountyAmount
  assertIfFlagThenNonZeroW clearedFlag ticks
  -- 2. Public prover key anchor commitment: `TurboSHAKE256("FDPK001" || proverSecret || dungeonRoot)`
  let pkMsg : WVec 8 := wvecAppend proverSecret dungeonRoot
  let pkHash ← turboShake1BlockW pfxProverPk pkMsg domainTs256
  assertEqVec pkHash proverPkCommit
  -- 3. Stage 1 trajectory + causal VOLE commitment:
  --    `h1 = TurboSHAKE256("FDRUN1A" || proverSecret || dungeonRoot || inputTapeCommit || causalVoleRoot)`
  let s1Msg : WVec 16 := wvecAppend (wvecAppend (wvecAppend proverSecret dungeonRoot) inputTapeCommit) causalVoleRoot
  let h1 ← turboShake1BlockW pfxStage1 s1Msg domainTs256
  -- 4. Stage 2 full-width outcome & escrow attestation:
  --    `h2 = TurboSHAKE256("FDRUN1B" || h1 || bountyAppTag || winnerOwnerRoot || score || ticks || crystalsPortals || bountyAmount)`
  let outcome4 : WVec 4 := wvec4 finalScore ticks crystalsPortals bountyAmount
  let s2Msg : WVec 16 := wvecAppend (wvecAppend (wvecAppend h1 bountyAppTag) winnerOwnerRoot) outcome4
  let h2 ← turboShake1BlockW pfxStage2 s2Msg domainTs256
  assertEqVec h2 attestationDigest
  return {
    dungeonRoot, inputTapeCommit, causalVoleRoot, bountyAppTag, winnerOwnerRoot,
    proverPkCommit, attestationDigest, finalScore, ticks, crystalsPortals, bountyAmount,
    clearedFlag, bountyEnabled, bountyClaimable, proverSecret
  }

/-- Compiled `SlabCircuit` for `flappy_run_v1.slbc`. -/
def flappyRunCircuit : SlabCircuit := SlabM.build flappyRunBuilder

/-- Exact compiled circuit handles (starting from `SlabSt.empty`). -/
def flappyRunHandles : FlappyRunHandles := (flappyRunBuilder.run SlabSt.empty).1

/-- Semantic validity predicate enforced by `flappyRunCircuit` on a witness trace `w`. -/
def FlappyRunValid (w : Nat → BitVec 64) (h : FlappyRunHandles) : Prop :=
  let h1 := turboShake1Block32 pfxStage1
    (h.proverSecret.vals w ++ h.dungeonRoot.vals w ++ h.inputTapeCommit.vals w ++ h.causalVoleRoot.vals w)
    domainTs256
  (h.clearedFlag.val w = 0#64 ∨ h.clearedFlag.val w = 1#64) ∧
  (h.bountyEnabled.val w = 0#64 ∨ h.bountyEnabled.val w = 1#64) ∧
  (h.bountyClaimable.val w = (h.clearedFlag.val w &&& h.bountyEnabled.val w)) ∧
  (h.bountyEnabled.val w = 1#64 → h.bountyAmount.val w ≠ 0#64) ∧
  (h.clearedFlag.val w = 1#64 → h.ticks.val w ≠ 0#64) ∧
  (h.proverPkCommit.vals w =
    turboShake1Block32 pfxProverPk (h.proverSecret.vals w ++ h.dungeonRoot.vals w) domainTs256) ∧
  (h.attestationDigest.vals w =
    turboShake1Block32 pfxStage2
      (h1 ++ h.bountyAppTag.vals w ++ h.winnerOwnerRoot.vals w ++
        [h.finalScore.val w, h.ticks.val w, h.crystalsPortals.val w, h.bountyAmount.val w])
      domainTs256)

private theorem flappyRunBuilder_pub_sound (w : Nat → BitVec 64) :
    SlabSoundPub w flappyRunBuilder (flappyPubWordsVal w) (FlappyRunValid w) := by
  have hPub : SlabSoundPub w allocFlappyPub
      (fun t =>
        t.1.vals w ++ t.2.1.vals w ++ t.2.2.1.vals w ++ t.2.2.2.1.vals w ++
        t.2.2.2.2.1.vals w ++ t.2.2.2.2.2.1.vals w ++ t.2.2.2.2.2.2.1.vals w ++
        [ t.2.2.2.2.2.2.2.1.val w, t.2.2.2.2.2.2.2.2.1.val w,
          t.2.2.2.2.2.2.2.2.2.1.val w, t.2.2.2.2.2.2.2.2.2.2.1.val w,
          t.2.2.2.2.2.2.2.2.2.2.2.1.val w, t.2.2.2.2.2.2.2.2.2.2.2.2.1.val w,
          t.2.2.2.2.2.2.2.2.2.2.2.2.2.val w ])
      (fun _ => True) := by
    refine ⟨fun s => ?_, ⟨fun _ _ => trivial⟩⟩
    simp [allocFlappyPub, allocPubVec, allocPubWord, SlabM.run_bind,
      WVec.vals, WVec.indices, WWord.val, List.append_assoc]
    rfl
  unfold flappyRunBuilder
  refine hPub.then_priv ?_ ?_ ?_
  · intro t s
    rcases t with ⟨dr, tc, cr, ba, wr, pk, ad, fs, tk, cp, am, cf, be, bc⟩
    simp [SlabM.run_bind, allocPrivVec_pubIoRev, assertBit01W_pubIoRev,
      emitRow_pubIoRev, assertIfFlagThenNonZeroW_pubIoRev, turboShake1BlockW_pubIoRev,
      assertEqVec_pubIoRev]
  · intro t s
    rcases t with ⟨dr, tc, cr, ba, wr, pk, ad, fs, tk, cp, am, cf, be, bc⟩
    rfl
  · intro t _
    rcases t with ⟨dr, tc, cr, ba, wr, pk, ad, fs, tk, cp, am, cf, be, bc⟩
    apply (allocPrivVec_sound w 4).step; intro ps _
    apply (assertBit01W_sound w cf).step; intro _ hCf
    apply (assertBit01W_sound w be).step; intro _ hBe
    apply (emitRow_sound w _).step; intro _ hClaimRow
    have hClaim : bc.val w = (cf.val w &&& be.val w) := by
      simp only [SlabAndRow.Sat, WWord.eval_lin] at hClaimRow
      exact (BitVec.xor_eq_zero_iff.1 hClaimRow).symm
    apply (assertIfFlagThenNonZeroW_sound w be am).step; intro _ hAmtNz
    apply (assertIfFlagThenNonZeroW_sound w cf tk).step; intro _ hTicksNz
    apply (turboShake1BlockW_sound w pfxProverPk (wvecAppend ps dr) domainTs256).step
    intro pkHash hPkHash
    apply (assertEqVec_sound w pkHash pk).step; intro _ hPkEq
    apply (turboShake1BlockW_sound w pfxStage1
      (wvecAppend (wvecAppend (wvecAppend ps dr) tc) cr) domainTs256).step
    intro h1 hH1
    apply (turboShake1BlockW_sound w pfxStage2
      (wvecAppend (wvecAppend (wvecAppend h1 ba) wr) (wvec4 fs tk cp am)) domainTs256).step
    intro h2 hH2
    apply (assertEqVec_sound w h2 ad).step; intro _ hAdEq
    apply SlabSound.pure
    refine ⟨hCf, hBe, hClaim, hAmtNz, hTicksNz, ?_, ?_⟩
    · rw [← hPkEq, hPkHash, wvecAppend_vals]
    · rw [← hAdEq, hH2, wvecAppend_vals, wvecAppend_vals, wvecAppend_vals, wvec4_vals, hH1,
        wvecAppend_vals, wvecAppend_vals, wvecAppend_vals, List.append_assoc, List.append_assoc,
        List.append_assoc, List.append_assoc]

/-- **Main Single-Source Flappy DREGGon Circuit Soundness Theorem (`flappyRunCircuit_sound`):**
Any witness trace `w` satisfying `flappyRunCircuit.Sat pubIo w` binds `pubIo` to the exact 35
full-width public words AND guarantees `FlappyRunValid w flappyRunHandles` (all 3 `TurboSHAKE256`
commitments including `proverPkCommit` and `causalVoleRoot`, exact boolean policy flags, nonzero
bounty when enabled, and nonzero ticks when cleared)! -/
theorem flappyRunCircuit_sound (w : Nat → BitVec 64) (pubIo : List (BitVec 64))
    (hsat : flappyRunCircuit.Sat pubIo w) :
    pubIo = flappyPubWordsVal w flappyRunHandles ∧ FlappyRunValid w flappyRunHandles :=
  SlabM.run_sound (flappyRunBuilder_pub_sound w) hsat

/-! ## Concrete Negative `#tooth` Refuters -/

#tooth tooth_flappy_zero_ticks_cannot_clear :
    -- Any trace satisfying `FlappyRunValid` with `clearedFlag = 1` MUST have `ticks ≠ 0` (`FD-01`).
    ∀ (w : Nat → BitVec 64),
      FlappyRunValid w flappyRunHandles →
      flappyRunHandles.clearedFlag.val w = 1#64 →
      flappyRunHandles.ticks.val w ≠ 0#64 := by
  intro w hValid hCleared
  exact hValid.2.2.2.2.1 hCleared

#tooth tooth_flappy_zero_bounty_enabled_rejected :
    -- Any trace satisfying `FlappyRunValid` with `bountyEnabled = 1` MUST have `bountyAmount ≠ 0` (`FD-10`).
    ∀ (w : Nat → BitVec 64),
      FlappyRunValid w flappyRunHandles →
      flappyRunHandles.bountyEnabled.val w = 1#64 →
      flappyRunHandles.bountyAmount.val w ≠ 0#64 := by
  intro w hValid hEnabled
  exact hValid.2.2.2.1 hEnabled

#tooth tooth_flappy_uncleared_run_not_claimable :
    -- Any trace satisfying `FlappyRunValid` with `clearedFlag = 0` MUST have `bountyClaimable = 0`.
    ∀ (w : Nat → BitVec 64),
      FlappyRunValid w flappyRunHandles →
      flappyRunHandles.clearedFlag.val w = 0#64 →
      flappyRunHandles.bountyClaimable.val w = 0#64 := by
  intro w hValid hZero
  have hc := hValid.2.2.1
  rw [hZero, BitVec.zero_and] at hc
  exact hc

/-- Encoded binary `SLBC` artifact bytes for `dreggference/flappy-dreggon/wasm/descriptors/flappy_run_v1.slbc`. -/
def flappyRunSlbcBytes : ByteArray :=
  encodeSlabCircuitSlbc flappyRunCircuit

/-- Static shape sanity check verifying exact word/pubIo layout used by the Rust witness filler. -/
theorem flappyRunCircuit_shape :
    flappyRunCircuit.pubIoWords = List.range 35 ∧
    flappyRunCircuit.numWords = 1018 ∧
    flappyRunHandles.proverSecret.indices = [35, 36, 37, 38] := by
  decide

end Dreggference.FlappyRunSlabEmit

#assert_std_axioms
  Dreggference.FlappyRunSlabEmit.assertBit01W_sound
  Dreggference.FlappyRunSlabEmit.assertIfFlagThenNonZeroW_sound
  Dreggference.FlappyRunSlabEmit.flappyRunCircuit_sound
  Dreggference.FlappyRunSlabEmit.tooth_flappy_zero_ticks_cannot_clear
  Dreggference.FlappyRunSlabEmit.tooth_flappy_zero_bounty_enabled_rejected
  Dreggference.FlappyRunSlabEmit.tooth_flappy_uncleared_run_not_claimable
  Dreggference.FlappyRunSlabEmit.flappyRunCircuit_shape
