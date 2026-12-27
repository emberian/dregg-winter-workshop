-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Prelude.CountingGame
import Dsig.Prelude.FinDist
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Prelude.OracleComp
import Dsig.Crypto.PadCouplingZk
import Dsig.Crypto.UniformZkWholeProofHvzk
import PanZk.Zkvm.HonestCoresCSound
import PanZk.Zkvm.NodeLogSigns
import PanZk.Zkvm.ClockWindowEnvelope
import PanZk.Zkvm.SolanaSquaredIdeal
import PanZk.Zkvm.SolanaSquaredBook.Queries
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound
import PanZk.Zkvm.SolanaSquaredBook.WindOut
import PanZk.Zkvm.SolanaSquaredBook.NotesOut
import PanZk.Zkvm.PrivateL3Svm
import PanZk.Bushel.SparseCompile
import PanZk.Bushel.PqQuorumWalletBook
import PanZk.Pool.AmbientFlowPrivacy

/-!
# SolanaSquared model soundness and probability bounds

Unifies the protocol, zero-knowledge, wallet, and L1 vault theorems of SolanaSquared inside a
single polynomial oracle-effect model (`Dsig.Prelude.OracleComp`) over the four-domain coproduct
signature `RO ⊕ₒ Sign ⊕ₒ KemRelease ⊕ₒ SvmHost`:

1. **`safety_and_finality` (Theorem 1):**
   Composes the compiled `HonestCoresC` / crash-consistent `NodeLogSigns` write-ahead log committee
   (`decideSignsOnce_eq_model`, `one_anchor_a_number`), general `(N_seats, f, quorum_k)` BFT quorum
   intersection (`N_seats + f < 2 * quorum_k`), the closed step-book L1 settlement soundness and
   ideal multi-asset conservation theorems (`closed_settles_on_l1`, `every_run_is_ideal`), and
   `OracleComp`'s lazy Random Oracle (`roZeroHit || roCollision`), round-by-round Fiat–Shamir
   (`lazyRo_rbr_fs_count_le`), and multi-key `SignsOnce` to single-key `EUF-CMA` reduction
   (`eufCmaReduction_advantage_bound`):
   `Pr[BadSafety] ≤ q_RO^2 / 2^256 + q_fs · ε_rbr + N_seats · Adv^{EUF-CMA}_{Sign}(B_sign)`.
   The corrupt seats are in the game: each signs whatever it is asked (`seatPlace`), so two
   conflicting certificates need a seat outside the corrupt set to have signed both, and
   `tooth_quorum_bound_is_needed` shows the bound on `quorum_k` cannot be one less.

2. **`censorship_and_exit` (Theorem 2):**
   Proves that even when `100%` of off-chain sequencers, provers, and committee seats halt or
   withhold shares, any holder with a valid settled state witness—covering untaken direct L1 forced
   entries (`ClockWindowEnvelope`), native/token/`Takes` accounts, `VkAccount`s that leave by a proof under their key,
   Option B `PqQuorumWallet` device-quorum and guardian-recovered smart wallets, and settled
   shielded notes—unilaterally freezes an inactive vault and exits on L1 within the bounded
   `settledAt + lease + wind + 1` window with failure probability at most `q_RO^2 / 2^256`.

3. **`gradual_release_privacy` (Theorem 3):**
   Proves that prior to anchor commit / threshold epoch share release (`f + e < k` via
   `decisionRule_exposure_lt_threshold`), any budgeted `OracleComp` adversary's total-variation
   distinguishing advantage between real and simulated sealed batch views (threshold KEM envelope,
   a proof transcript whose prover coins pair off between any two valid witnesses
   (`HidingProofView`), and salted sparse Merkle leaf delta via `saltedLeaf_hides_value` /
   `saltSwap`) satisfies:
   `Adv_priv ≤ Adv_{KemRelease}(B_kem) + q_RO / |Salt|`
   (with `Adv_{KemRelease}(B_kem) = M · Adv^{IND-CCA}_{KEM}(R(B_kem))` via
   `kemReleaseReduction_advantage_eq`; the proof costs nothing, by the pairing).
   Two proof systems give the pairing: the whole-proof view of a `UniformWholeSystem` under its rank
   conditions (`uniformWholeView`, `gradual_release_privacy_uniformWhole`), and the pad machine of
   `PadCouplingZk` (`padCouplingView`), a model with no verifier in which each message has a pad of
   its own.

4. **`inhabited_solanaSquared_capstone_world` & Four `#tooth` Mutation Gates:**
   Constructs a concrete 4-seat (`f = 1`, quorum `3`) settled-batch, shielded-note, and Option B
   `PqQuorumWallet` world over a whole-key `SolanaSquared` state tree built inside `lazyRoRun`
   at `2^256` digest cardinality, instantiating Theorems 1–3 simultaneously, alongside four
   checked examples showing why the corresponding hypotheses matter. The example uses finite
   model handlers. It establishes joint satisfiability, without assigning concrete security levels
   to the signature or KEM implementations.
   - `tooth_without_signsOnce_zero_forgery_equivocation`
   - `tooth_quorum_bound_is_needed`
   - `tooth_premature_kemRelease_breaks_privacy`
   - `tooth_omitted_direct_l1_exit_breaks_censorship`
-/

namespace PanZk.Zkvm.SolanaSquaredSecurityCapstone

set_option autoImplicit false

open Dsig.Prelude.CountingGame
open Dsig.Prelude.FinDist
open Dsig.Prelude.ProbabilisticRelationalHoare (finProdSplit finProdJoin finProdSplit_join finProdJoin_split
  qsum_mul_prod qsum_fiber_partition)
open Dsig.Prelude.OracleComp
open Dsig.Crypto.PadCouplingZk
open PanZk.Zkvm.SolanaSquared (L2State Account VkAccount Key Asset native header FloorHolds applyAll supply net Ideal Agreed AllHomed every_run_is_ideal)
open PanZk.Zkvm.SolanaSquared.Book (Dg Word Comp Asked Broken Clash ZeroBlock Vault Moves Reached Under
  ClosedStep Permutation Seal Crossing chain chainFrom ChainIn TreeIn Path treeRoot accLeaf setLeaf
  rootOf commit wide nar nar_wide w64 lim vaultW enc portW tagPlain tagFloor emptyData
  inBlocks outBlocks zeroAc Ac Left Cx Step Run BookStep RunsHere Rest D50 headDg headD50 twoBlocks
  instanceBlocks solanaBlocks accBlocks topBlocks NextDeposits bookCfg bookCfg_ok closedBackend
  closed_settles_on_l1 no_permanent_lock_under_dead_committee every_vk_account_can_escape_frozen_vault
  proved_exit_keeps_the_floor every_note_can_leave_frozen_vault a_frozen_vault_pays_every_note
  SpendSeen Takes Opens l1Backend exitLeg exitTx noteOut legOf homeOf stand legs out
  lam slot slotOf proofAge)

/-! ## 1. 256-Bit Digest Bijection, Lazy RO Bridge & `RO ⊕ₒ Sign ⊕ₒ KemRelease ⊕ₒ SvmHost` -/

/-- Cardinality `2 ^ 256` of 4-limb 64-bit compression digests (`Dg`). -/
abbrev R256 : Nat := 2 ^ 256

theorem r256_pos : 0 < R256 := Nat.two_pow_pos 256

private abbrev u64Card : Nat := 2 ^ 64

private theorem u64Card_pos : 0 < u64Card := Nat.two_pow_pos 64

private theorem r256_eq_limbs : u64Card * (u64Card * (u64Card * u64Card)) = R256 := by
  show 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) = 2 ^ 256
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]

private theorem radix_step_lt {B x m P : Nat} (hx : x < B) (hm : m < P) :
    x + B * m < B * P := by
  have hm1 : m + 1 ≤ P := Nat.succ_le_of_lt hm
  have hMul : B * (m + 1) ≤ B * P := Nat.mul_le_mul_left B hm1
  have hAdd : B * m + x < B * m + B := Nat.add_lt_add_left hx (B * m)
  rw [Nat.add_comm x (B * m)]
  rw [Nat.mul_add, Nat.mul_one] at hMul
  exact Nat.lt_of_lt_of_le hAdd hMul

/-- Decode a `Fin (2 ^ 256)` random-oracle coin into a 4-word `Dg`. -/
def dgOfFin256 (y : Fin R256) : Dg :=
  let v := y.val
  ⟨w64 (v % u64Card),
   w64 ((v / u64Card) % u64Card),
   w64 ((v / (u64Card * u64Card)) % u64Card),
   w64 (v / (u64Card * (u64Card * u64Card)))⟩

/-- Encode a 4-word `Dg` into `Fin (2 ^ 256)`. -/
def fin256OfDg (x : Dg) : Fin R256 :=
  ⟨x.a.toNat + u64Card * (x.b.toNat + u64Card * (x.c.toNat + u64Card * x.d.toNat)), by
    rw [← r256_eq_limbs]
    exact radix_step_lt x.a.isLt
      (radix_step_lt x.b.isLt
        (radix_step_lt x.c.isLt x.d.isLt))⟩

theorem fin256OfDg_dgOfFin256 (y : Fin R256) : fin256OfDg (dgOfFin256 y) = y := by
  apply Fin.ext
  dsimp only [fin256OfDg, dgOfFin256, w64]
  simp only [BitVec.toNat_ofNat]
  have h0 : (y.val % u64Card) % u64Card = y.val % u64Card :=
    Nat.mod_eq_of_lt (Nat.mod_lt _ u64Card_pos)
  have h1 : ((y.val / u64Card) % u64Card) % u64Card = (y.val / u64Card) % u64Card :=
    Nat.mod_eq_of_lt (Nat.mod_lt _ u64Card_pos)
  have h2 : ((y.val / (u64Card * u64Card)) % u64Card) % u64Card =
      (y.val / (u64Card * u64Card)) % u64Card :=
    Nat.mod_eq_of_lt (Nat.mod_lt _ u64Card_pos)
  have h3Lt : y.val / (u64Card * (u64Card * u64Card)) < u64Card := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm (u64Card * (u64Card * u64Card)) u64Card, r256_eq_limbs]
    exact y.isLt
  have h3 : (y.val / (u64Card * (u64Card * u64Card))) % u64Card =
      y.val / (u64Card * (u64Card * u64Card)) :=
    Nat.mod_eq_of_lt h3Lt
  rw [h0, h1, h2, h3]
  have hd3 : y.val / (u64Card * (u64Card * u64Card)) =
      ((y.val / u64Card) / u64Card) / u64Card := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hd2 : y.val / (u64Card * u64Card) = (y.val / u64Card) / u64Card := by
    rw [Nat.div_div_eq_div_mul]
  rw [hd3, hd2,
      Nat.mod_add_div ((y.val / u64Card) / u64Card) u64Card,
      Nat.mod_add_div (y.val / u64Card) u64Card,
      Nat.mod_add_div y.val u64Card]

theorem dgOfFin256_fin256OfDg (x : Dg) : dgOfFin256 (fin256OfDg x) = x := by
  have ha := x.a.isLt
  have hb := x.b.isLt
  have hc := x.c.isLt
  let m2 := x.c.toNat + u64Card * x.d.toNat
  let m1 := x.b.toNat + u64Card * m2
  let v := x.a.toNat + u64Card * m1
  have hv0 : v % u64Card = x.a.toNat := by
    dsimp only [v]
    rw [Nat.mul_comm u64Card m1, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt ha
  have hdiv1 : v / u64Card = m1 := by
    dsimp only [v]
    rw [Nat.mul_comm u64Card m1, Nat.add_mul_div_right _ _ u64Card_pos,
        Nat.div_eq_of_lt ha, Nat.zero_add]
  have hv1 : (v / u64Card) % u64Card = x.b.toNat := by
    rw [hdiv1]
    dsimp only [m1]
    rw [Nat.mul_comm u64Card m2, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hb
  have hdiv2 : v / (u64Card * u64Card) = m2 := by
    rw [← Nat.div_div_eq_div_mul, hdiv1]
    dsimp only [m1]
    rw [Nat.mul_comm u64Card m2, Nat.add_mul_div_right _ _ u64Card_pos,
        Nat.div_eq_of_lt hb, Nat.zero_add]
  have hv2 : (v / (u64Card * u64Card)) % u64Card = x.c.toNat := by
    rw [hdiv2]
    dsimp only [m2]
    rw [Nat.mul_comm u64Card x.d.toNat, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hc
  have hdiv3 : v / (u64Card * (u64Card * u64Card)) = x.d.toNat := by
    rw [← Nat.mul_assoc, ← Nat.div_div_eq_div_mul, hdiv2]
    dsimp only [m2]
    rw [Nat.mul_comm u64Card x.d.toNat, Nat.add_mul_div_right _ _ u64Card_pos,
        Nat.div_eq_of_lt hc, Nat.zero_add]
  apply Dg.ext <;> dsimp only [dgOfFin256, fin256OfDg, w64]
  · change BitVec.ofNat 64 (v % u64Card) = x.a
    rw [hv0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · change BitVec.ofNat 64 ((v / u64Card) % u64Card) = x.b
    rw [hv1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · change BitVec.ofNat 64 ((v / (u64Card * u64Card)) % u64Card) = x.c
    rw [hv2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · change BitVec.ofNat 64 (v / (u64Card * (u64Card * u64Card))) = x.d
    rw [hdiv3, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem dgOfFin256_inj {y₁ y₂ : Fin R256} (h : dgOfFin256 y₁ = dgOfFin256 y₂) : y₁ = y₂ := by
  have := congrArg fin256OfDg h
  rwa [fin256OfDg_dgOfFin256, fin256OfDg_dgOfFin256] at this

theorem dgOfFin256_eq_zero_iff (y : Fin R256) : dgOfFin256 y = Dg.zero ↔ y.val = 0 := by
  constructor
  · intro h
    have hf := congrArg fin256OfDg h
    rw [fin256OfDg_dgOfFin256] at hf
    exact congrArg Fin.val hf
  · intro h0
    have hy : y = ⟨0, r256_pos⟩ := Fin.ext h0
    subst hy
    rfl

/-- Interpret a lazy-sampled Random Oracle table `tab` as a `SolanaSquared.Book.Comp` compression
function paired with the located queried-pair predicate `askedOfRoTable tab`. -/
def compOfRoTable (tab : RoTable (Dg × Dg) R256) : Comp :=
  fun a b =>
    match roLookup (a, b) tab with
    | some y => dgOfFin256 y
    | none   => Dg.zero

/-- Located queried-block predicate corresponding to `tab`. -/
def askedOfRoTable (tab : RoTable (Dg × Dg) R256) : Asked :=
  fun a b => (roLookup (a, b) tab).isSome = true

private theorem mem_imp_roZeroHit {Q : Type} {R : Nat} {p : Q × Fin R} (h0 : p.2.val = 0) :
    {tab : RoTable Q R} → p ∈ tab → roZeroHit tab = true
  | [], hp => nomatch hp
  | hd :: tl, hp => by
    unfold roZeroHit
    simp only [List.any_cons, Bool.or_eq_true]
    rcases List.mem_cons.mp hp with rfl | htl
    · exact Or.inl (by simp [h0])
    · exact Or.inr (mem_imp_roZeroHit h0 htl)

private theorem distinct_pair_mem_imp_roCollision {Q : Type} [DecidableEq Q] {R : Nat}
    {x₁ x₂ : Q} {y : Fin R} (hne : x₁ ≠ x₂) :
    {tab : RoTable Q R} → (x₁, y) ∈ tab → (x₂, y) ∈ tab → roCollision tab = true
  | [], h₁, _ => nomatch h₁
  | (k, v) :: tl, h₁, h₂ => by
    unfold roCollision
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    rcases List.mem_cons.mp h₁ with he₁ | ht₁ <;> rcases List.mem_cons.mp h₂ with he₂ | ht₂
    · injection he₁ with hk₁ _
      injection he₂ with hk₂ _
      exact absurd (hk₁.trans hk₂.symm) hne
    · injection he₁ with hk₁ hv₁
      subst hk₁ hv₁
      exact Or.inl ⟨(x₂, y), ht₂, hne.symm, rfl⟩
    · injection he₂ with hk₂ hv₂
      subst hk₂ hv₂
      exact Or.inl ⟨(x₁, y), ht₁, hne, rfl⟩
    · exact Or.inr (distinct_pair_mem_imp_roCollision hne ht₁ ht₂)

/-- **Exact Located Bridge (`broken_compOfRoTable_imp_roBad`):**
Any `SolanaSquared.Book.Broken` witness (`Clash ∨ ZeroBlock`) on `(compOfRoTable tab, askedOfRoTable tab)`
triggers `roZeroHit tab || roCollision tab = true`. -/
theorem broken_compOfRoTable_imp_roBad (tab : RoTable (Dg × Dg) R256)
    (hBroken : Broken (compOfRoTable tab) (askedOfRoTable tab)) :
    (roZeroHit tab || roCollision tab) = true := by
  rw [Bool.or_eq_true]
  rcases hBroken with ⟨a, b, c, d, hq₁, hq₂, hne, hEq⟩ | ⟨a, b, hq, hZero⟩
  · unfold askedOfRoTable at hq₁ hq₂
    unfold compOfRoTable at hEq
    cases hL₁ : roLookup (a, b) tab with
    | none => rw [hL₁] at hq₁; cases hq₁
    | some y₁ =>
      cases hL₂ : roLookup (c, d) tab with
      | none => rw [hL₂] at hq₂; cases hq₂
      | some y₂ =>
        rw [hL₁, hL₂] at hEq
        have hy : y₁ = y₂ := dgOfFin256_inj hEq
        subst hy
        exact Or.inr (distinct_pair_mem_imp_roCollision hne
          (roLookup_some_mem hL₁) (roLookup_some_mem hL₂))
  · unfold askedOfRoTable at hq
    unfold compOfRoTable at hZero
    cases hL : roLookup (a, b) tab with
    | none => rw [hL] at hq; cases hq
    | some y =>
      rw [hL] at hZero
      have hy0 : y.val = 0 := (dgOfFin256_eq_zero_iff y).mp hZero
      exact Or.inl (mem_imp_roZeroHit hy0 (roLookup_some_mem hL))

private theorem two_q_add_pred_le_two_sq : (q : Nat) → 2 * q + q * (q - 1) ≤ 2 * (q * q)
  | 0 => Nat.le_refl 0
  | k + 1 => by
    simp only [Nat.add_sub_cancel]
    have hL : 2 * (k + 1) + (k + 1) * k = (k + 1) * (k + 2) := by
      rw [Nat.mul_add (k + 1) k 2, Nat.mul_comm 2 (k + 1), Nat.add_comm]
    have hR : 2 * ((k + 1) * (k + 1)) = (k + 1) * (2 * k + 2) := by
      calc 2 * ((k + 1) * (k + 1))
          = (k + 1) * (2 * (k + 1)) := Nat.mul_left_comm 2 (k + 1) (k + 1)
        _ = (k + 1) * (2 * k + 2) := by rw [Nat.mul_add 2 k 1]
    rw [hL, hR]
    exact Nat.mul_le_mul_left (k + 1) (by omega)

/-- **Combined `ZeroBlock` + Collision Quadratic Bound (`lazyRo_broken_count_le_sq`):**
For every query budget `q : Nat` (`0, 1, 2, ...`), the combined `ZeroBlock ∨ Collision` coin count of
`lazyRoRun` satisfies `countBad * R ≤ q^2 * R^q` (`Pr[Broken] ≤ q^2 / R`). -/
theorem lazyRo_broken_count_le_sq {Q α : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R)
    (q : Nat) {b : Budget (roSpec Q R)} (c : OracleComp (roSpec Q R) α)
    (hw : WithinBudget b c) (hq : b.perDom () ≤ q) :
    countBadFin (powCoins R q) (fun ω =>
      let tab := (lazyRoRun hR q c [] ω).1
      roZeroHit tab || roCollision tab) * R ≤
      (q * q) * powCoins R q := by
  have hU := lazyRo_union_bad_count_le hR (fun _ _ => false) 0 q
    (fun _ => by simp [countBadFin, countBad, qsum_const]) c hw hq
  have hSimp :
      (fun ω =>
        let tab := (lazyRoRun hR q c [] ω).1
        roZeroHit tab || roCollision tab || roRbrHit (fun _ _ => false) tab) =
      (fun ω =>
        let tab := (lazyRoRun hR q c [] ω).1
        roZeroHit tab || roCollision tab) := by
    funext ω
    have hF : roRbrHit (fun _ _ => false) (lazyRoRun hR q c [] ω).1 = false := by
      unfold roRbrHit
      induction (lazyRoRun hR q c [] ω).1 with
      | nil => rfl
      | cons _ tl ih => exact ih
    dsimp only
    rw [hF, Bool.or_false]
  rw [hSimp] at hU
  simp only [Nat.mul_zero, Nat.add_zero] at hU
  have hSq := Nat.mul_le_mul_right (powCoins R q) (two_q_add_pred_le_two_sq q)
  have h2 :
      2 * (countBadFin (powCoins R q) (fun ω =>
        let tab := (lazyRoRun hR q c [] ω).1
        roZeroHit tab || roCollision tab) * R) ≤
      2 * ((q * q) * powCoins R q) := by
    rw [← Nat.mul_assoc 2 _ R, ← Nat.mul_assoc 2 (q * q)]
    exact Nat.le_trans hU hSq
  exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)

/-! ### Composed 4-Oracle Signature `RO ⊕ₒ Sign ⊕ₒ KemRelease ⊕ₒ SvmHost` & Effect Lenses -/

/-- Two-channel Random Oracle signature: `.inl ()` serves `256`-bit block/tree compressions (`R256`),
and `.inr ()` serves Fiat–Shamir challenges (`Fin R_fs`). -/
abbrev roTwoSpec (Q_fs : Type) (R_fs : Nat) : OracleSpec :=
  roSpec (Dg × Dg) R256 ⊕ₒ roSpec Q_fs R_fs

/-- L1 / `Svm` host execution and direct log oracle interface. -/
abbrev svmHostSpec (HostAsk HostAns : Type) : OracleSpec :=
  OracleSpec.single HostAsk HostAns

/-- **Top-Level SolanaSquared Polynomial Oracle Signature (`RO ⊕ₒ Sign ⊕ₒ KemRelease ⊕ₒ SvmHost`).** -/
abbrev solanaSquaredOracleSpec
    (Q_fs : Type) (R_fs : Nat)
    (N_seats : Nat) (Msg Sig : Type)
    (M_slots SCoins : Nat) (DK CT Key : Type)
    (HostAsk HostAns : Type) : OracleSpec :=
  roTwoSpec Q_fs R_fs ⊕ₒ
    multiSignSpec N_seats Msg Sig ⊕ₒ
      multiKemSpec M_slots SCoins DK CT Key ⊕ₒ
        svmHostSpec HostAsk HostAns

/-- Cartesian effect lens embedding `RO` into `RO ⊕ₒ Sign ⊕ₒ KemRelease ⊕ₒ SvmHost`. -/
def roCartesianLens {Q_fs : Type} {R_fs N_seats : Nat} {Msg Sig : Type}
    {M_slots SCoins : Nat} {DK CT Key HostAsk HostAns : Type} :
    CartesianLens (roTwoSpec Q_fs R_fs)
      (solanaSquaredOracleSpec Q_fs R_fs N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) :=
  CartesianLens.inl _ _

/-- Cartesian effect lens embedding `Sign` into `RO ⊕ₒ Sign ⊕ₒ KemRelease ⊕ₒ SvmHost`. -/
def signCartesianLens {Q_fs : Type} {R_fs N_seats : Nat} {Msg Sig : Type}
    {M_slots SCoins : Nat} {DK CT Key HostAsk HostAns : Type} :
    CartesianLens (multiSignSpec N_seats Msg Sig)
      (solanaSquaredOracleSpec Q_fs R_fs N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) :=
  CartesianLens.comp (CartesianLens.inr _ _) (CartesianLens.inl _ _)

/-- Cartesian effect lens embedding `KemRelease` into `RO ⊕ₒ Sign ⊕ₒ KemRelease ⊕ₒ SvmHost`. -/
def kemCartesianLens {Q_fs : Type} {R_fs N_seats : Nat} {Msg Sig : Type}
    {M_slots SCoins : Nat} {DK CT Key HostAsk HostAns : Type} :
    CartesianLens (multiKemSpec M_slots SCoins DK CT Key)
      (solanaSquaredOracleSpec Q_fs R_fs N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) :=
  CartesianLens.comp (CartesianLens.inr _ _)
    (CartesianLens.comp (CartesianLens.inr _ _) (CartesianLens.inl _ _))

/-- Cartesian effect lens embedding `SvmHost` into `RO ⊕ₒ Sign ⊕ₒ KemRelease ⊕ₒ SvmHost`. -/
def svmHostCartesianLens {Q_fs : Type} {R_fs N_seats : Nat} {Msg Sig : Type}
    {M_slots SCoins : Nat} {DK CT Key HostAsk HostAns : Type} :
    CartesianLens (svmHostSpec HostAsk HostAns)
      (solanaSquaredOracleSpec Q_fs R_fs N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) :=
  CartesianLens.comp (CartesianLens.inr _ _)
    (CartesianLens.comp (CartesianLens.inr _ _) (CartesianLens.inr _ _))

/-- Dependent tape state packaging `lazyRoRun` as a composable `StatefulHandler`. -/
structure LazyRoState (Q : Type) (R : Nat) where
  rem  : Nat
  tab  : RoTable Q R
  tape : Fin (powCoins R rem)

/-- `StatefulHandler` realizing `q`-budget lazy Random Oracle sampling identically to `lazyRoRun`. -/
def lazyRoHandler {Q : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R) (q : Nat) :
    StatefulHandler (roSpec Q R) (LazyRoState Q R) where
  coins    := powCoins R q
  coinsPos := powCoins_pos hR q
  init     := fun ω => ⟨q, [], ω⟩
  handle   := fun st () x =>
    match st with
    | ⟨0, tab, ω⟩ =>
      match roLookup x tab with
      | some y => (⟨0, tab, ω⟩, y)
      | none   => (⟨0, (x, ⟨0, hR⟩) :: tab, ω⟩, ⟨0, hR⟩)
    | ⟨k + 1, tab, ω⟩ =>
      let p := finProdSplit ω
      match roLookup x tab with
      | some y => (⟨k, tab, p.2⟩, y)
      | none   => (⟨k, (x, p.1) :: tab, p.2⟩, p.1)

theorem lazyRoHandler_runFrom_eq {Q α : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R) (q : Nat) :
    ∀ (k : Nat) (c : OracleComp (roSpec Q R) α) (tab : RoTable Q R) (ω : Fin (powCoins R k)),
      let res := (lazyRoHandler hR q).runFrom ⟨k, tab, ω⟩ c
      (res.1.tab, res.2) = lazyRoRun hR k c tab ω := by
  intro k c
  induction c generalizing k with
  | pure a => intros; rfl
  | query u x cont ih =>
    cases u
    intro tab ω
    cases k with
    | zero =>
      cases hL : roLookup x tab <;>
        simpa only [StatefulHandler.runFrom, lazyRoHandler, lazyRoRun, hL] using ih _ _ _ _
    | succ k' =>
      cases hL : roLookup x tab <;>
        simpa only [StatefulHandler.runFrom, lazyRoHandler, lazyRoRun, hL] using ih _ _ _ _

/-- Partially evaluate the right component `H₂` of a coproduct computation `spec₁ ⊕ₒ spec₂`,
leaving an `OracleComp spec₁` computation that preserves `spec₁`'s query budget. -/
def sliceRight {spec₁ spec₂ : OracleSpec} {S₂ α : Type}
    (H₂ : StatefulHandler spec₂ S₂) :
    S₂ → OracleComp (spec₁ ⊕ₒ spec₂) α → OracleComp spec₁ (S₂ × α)
  | st₂, .pure a => .pure (st₂, a)
  | st₂, .query (.inl i) ask cont =>
    .query i ask (fun ans => sliceRight H₂ st₂ (cont ans))
  | st₂, .query (.inr j) ask cont =>
    let (st₂', ans) := H₂.handle st₂ j ask
    sliceRight H₂ st₂' (cont ans)

/-- Left-projected budget over `spec₁` from a coproduct budget `b : Budget (spec₁ ⊕ₒ spec₂)`. -/
def projBudgetLeft {spec₁ spec₂ : OracleSpec} (b : Budget (spec₁ ⊕ₒ spec₂)) : Budget spec₁ where
  perDom := fun i => b.perDom (.inl i)
  steps  := b.steps

theorem withinBudget_sliceRight {spec₁ spec₂ : OracleSpec} {S₂ α : Type}
    [DecidableEq spec₁.ι] [DecidableEq spec₂.ι]
    (H₂ : StatefulHandler spec₂ S₂) {b : Budget (spec₁ ⊕ₒ spec₂)}
    {c : OracleComp (spec₁ ⊕ₒ spec₂) α} (hw : WithinBudget b c) :
    ∀ st₂ : S₂, WithinBudget (projBudgetLeft b) (sliceRight H₂ st₂ c) := by
  induction hw with
  | pure b a =>
    intro st₂
    exact .pure (projBudgetLeft b) (st₂, a)
  | @query b dom ask cont hSteps hDom _ ih =>
    intro st₂
    cases dom with
    | inl i =>
      dsimp only [sliceRight]
      refine .query i ask _ hSteps hDom (fun y => ?_)
      refine withinBudget_mono (ih y st₂) ⟨fun k => ?_, Nat.le_refl _⟩
      dsimp only [projBudgetLeft, Budget.consume]
      by_cases hk : k = i
      · subst hk; simp
      · have hne : (Sum.inl k : Sum spec₁.ι spec₂.ι) ≠ Sum.inl i := fun e => hk (Sum.inl.inj e)
        simp [hk, hne]
    | inr j =>
      dsimp only [sliceRight]
      refine withinBudget_mono (ih (H₂.handle st₂ j ask).2 (H₂.handle st₂ j ask).1) ⟨fun k => ?_, ?_⟩
      · dsimp only [projBudgetLeft, Budget.consume]
        simp
      · dsimp only [projBudgetLeft, Budget.consume]
        omega

theorem runFrom_sum_eq_sliceRight {spec₁ spec₂ : OracleSpec} {S₁ S₂ α : Type}
    (H₁ : StatefulHandler spec₁ S₁) (H₂ : StatefulHandler spec₂ S₂) :
    ∀ (c : OracleComp (spec₁ ⊕ₒ spec₂) α) (st₁ : S₁) (st₂ : S₂),
      let rSum := (StatefulHandler.sum H₁ H₂).runFrom (st₁, st₂) c
      let rSl  := H₁.runFrom st₁ (sliceRight H₂ st₂ c)
      rSum = ((rSl.1, rSl.2.1), rSl.2.2) := by
  intro c
  induction c with
  | pure _ => intros; rfl
  | query dom ask cont ih =>
    intro st₁ st₂
    cases dom with
    | inl i =>
      dsimp only [StatefulHandler.runFrom, StatefulHandler.sum, sliceRight]
      exact ih (H₁.handle st₁ i ask).2 (H₁.handle st₁ i ask).1 st₂
    | inr j =>
      dsimp only [StatefulHandler.runFrom, StatefulHandler.sum, sliceRight]
      exact ih (H₂.handle st₂ j ask).2 st₁ (H₂.handle st₂ j ask).1

/-- Partially evaluate the left component `H₁` of `spec₁ ⊕ₒ spec₂`, leaving an `OracleComp spec₂`. -/
def sliceLeft {spec₁ spec₂ : OracleSpec} {S₁ α : Type}
    (H₁ : StatefulHandler spec₁ S₁) :
    S₁ → OracleComp (spec₁ ⊕ₒ spec₂) α → OracleComp spec₂ (S₁ × α)
  | st₁, .pure a => .pure (st₁, a)
  | st₁, .query (.inl i) ask cont =>
    let (st₁', ans) := H₁.handle st₁ i ask
    sliceLeft H₁ st₁' (cont ans)
  | st₁, .query (.inr j) ask cont =>
    .query j ask (fun ans => sliceLeft H₁ st₁ (cont ans))

/-- Right-projected budget over `spec₂` from `b : Budget (spec₁ ⊕ₒ spec₂)`. -/
def projBudgetRight {spec₁ spec₂ : OracleSpec} (b : Budget (spec₁ ⊕ₒ spec₂)) : Budget spec₂ where
  perDom := fun j => b.perDom (.inr j)
  steps  := b.steps

theorem withinBudget_sliceLeft {spec₁ spec₂ : OracleSpec} {S₁ α : Type}
    [DecidableEq spec₁.ι] [DecidableEq spec₂.ι]
    (H₁ : StatefulHandler spec₁ S₁) {b : Budget (spec₁ ⊕ₒ spec₂)}
    {c : OracleComp (spec₁ ⊕ₒ spec₂) α} (hw : WithinBudget b c) :
    ∀ st₁ : S₁, WithinBudget (projBudgetRight b) (sliceLeft H₁ st₁ c) := by
  induction hw with
  | pure b a =>
    intro st₁
    exact .pure (projBudgetRight b) (st₁, a)
  | @query b dom ask cont hSteps hDom _ ih =>
    intro st₁
    cases dom with
    | inl i =>
      dsimp only [sliceLeft]
      refine withinBudget_mono (ih (H₁.handle st₁ i ask).2 (H₁.handle st₁ i ask).1) ⟨fun k => ?_, ?_⟩
      · dsimp only [projBudgetRight, Budget.consume]
        simp
      · dsimp only [projBudgetRight, Budget.consume]
        omega
    | inr j =>
      dsimp only [sliceLeft]
      refine .query j ask _ hSteps hDom (fun y => ?_)
      refine withinBudget_mono (ih y st₁) ⟨fun k => ?_, Nat.le_refl _⟩
      dsimp only [projBudgetRight, Budget.consume]
      by_cases hk : k = j
      · subst hk; simp
      · have hne : (Sum.inr k : Sum spec₁.ι spec₂.ι) ≠ Sum.inr j := fun e => hk (Sum.inr.inj e)
        simp [hk, hne]

theorem runFrom_sum_eq_sliceLeft {spec₁ spec₂ : OracleSpec} {S₁ S₂ α : Type}
    (H₁ : StatefulHandler spec₁ S₁) (H₂ : StatefulHandler spec₂ S₂) :
    ∀ (c : OracleComp (spec₁ ⊕ₒ spec₂) α) (st₁ : S₁) (st₂ : S₂),
      let rSum := (StatefulHandler.sum H₁ H₂).runFrom (st₁, st₂) c
      let rSl  := H₂.runFrom st₂ (sliceLeft H₁ st₁ c)
      rSum = ((rSl.2.1, rSl.1), rSl.2.2) := by
  intro c
  induction c with
  | pure _ => intros; rfl
  | query dom ask cont ih =>
    intro st₁ st₂
    cases dom with
    | inl i =>
      dsimp only [StatefulHandler.runFrom, StatefulHandler.sum, sliceLeft]
      exact ih (H₁.handle st₁ i ask).2 (H₁.handle st₁ i ask).1 st₂
    | inr j =>
      dsimp only [StatefulHandler.runFrom, StatefulHandler.sum, sliceLeft]
      exact ih (H₂.handle st₂ j ask).2 st₁ (H₂.handle st₂ j ask).1

/-! ## 2. Theorem 1 — `safety_and_finality` -/

/-- Anchor seal vote signed by a committee seat at `(run, seq, round)` over `(inputsRoot, daRoot)`. -/
structure AnchorVote where
  run        : Nat
  seq        : Nat
  round      : Nat
  inputsRoot : Dg
  daRoot     : Dg
  deriving DecidableEq, Repr

/-- The WAL place of an `AnchorVote` is `(run, seq, round)`. -/
def AnchorVote.place (v : AnchorVote) : Nat × Nat × Nat :=
  (v.run, v.seq, v.round)

/-- Where a seat's log holds a vote. -/
abbrev SeatPlace : Type := (Nat × Nat × Nat) × Option AnchorVote

/-- The place at which seat `j` records `v` before it signs. An honest seat records by
`(run, seq, round)`, so it signs one vote there. A corrupt seat keeps no such rule: every vote has a
place of its own, and the seat signs any number of votes at one `(run, seq, round)`. -/
def seatPlace {N_seats : Nat} (isCorrupt : Fin N_seats → Bool) (j : Fin N_seats) (v : AnchorVote) :
    SeatPlace :=
  (v.place, if isCorrupt j then some v else none)

theorem seatPlace_honest_same {N_seats : Nat} {isCorrupt : Fin N_seats → Bool} {j : Fin N_seats}
    (hHon : isCorrupt j = false) {v₁ v₂ : AnchorVote} (h : v₁.place = v₂.place) :
    seatPlace isCorrupt j v₁ = seatPlace isCorrupt j v₂ := by
  simp [seatPlace, hHon, h]

/-- A corrupt seat's places never collide: its log refuses nothing. -/
theorem seatPlace_corrupt_inj {N_seats : Nat} {isCorrupt : Fin N_seats → Bool} {j : Fin N_seats}
    (hBad : isCorrupt j = true) {v₁ v₂ : AnchorVote}
    (h : seatPlace isCorrupt j v₁ = seatPlace isCorrupt j v₂) : v₁ = v₂ := by
  exact (by simpa [seatPlace, hBad] using h : v₁.place = v₂.place ∧ v₁ = v₂).2

/-- Projection into `HonestCoresCSound.WalEntry` (combining `inputsRoot` and `daRoot` by XOR for C
header pre-check, paired with exact equality in `HonestCoresCSound.recordOnce`). -/
def AnchorVote.kind : PanZk.Zkvm.NodeLogSigns.Kind (Nat × Nat × Nat) (Dg × Dg) AnchorVote where
  place  := AnchorVote.place
  number := fun p => p.2.1
  body   := fun v => (v.inputsRoot, v.daRoot)

def anchorDigest4 (b : Dg × Dg) : Dg :=
  ⟨b.1.a ^^^ b.2.a, b.1.b ^^^ b.2.b, b.1.c ^^^ b.2.c, b.1.d ^^^ b.2.d⟩

/-- **Compiled `HonestCoresC.decideSignsOnce` & Durable `NodeLogSigns` WAL Bridge:**
1. On any 64-bit `(floor, cand, recs)`, `HonestCoresC.decideSignsOnce` equals `modelSignsOnce`
   (`HonestCoresCSound.decideSignsOnce_eq_model`), and `HonestCoresCSound.recordOnce` equals
   `NodeLogSigns.answer` (`HonestCoresCSound.recordOnce_is_answer`);
2. Across any crash-consistent `NodeLogSigns.Life` on disk (with arbitrary power cuts `Step.cut`
   and log compactions `Step.anew`), `NodeLogSigns.one_anchor_a_number` guarantees at most one
   anchor `(inputs, da, vote)` ever leaves an honest seat at sequence number `n`. -/
theorem honestCoresC_and_nodeLog_wal_sound
    (floor : Nat) (cand : PanZk.Zkvm.HonestCoresCSound.WalEntry)
    (recs : List PanZk.Zkvm.HonestCoresCSound.WalEntry)
    (hFloor : floor < 2 ^ 64)
    (hcRun : cand.run < 2 ^ 64) (hcH : cand.height < 2 ^ 64) (hcRnd : cand.round < 2 ^ 64)
    (hRecs : ∀ e ∈ recs, e.run < 2 ^ 64 ∧ e.height < 2 ^ 64 ∧ e.round < 2 ^ 64)
    (hLen : 9 + 7 * recs.length < 2 ^ 64)
    {C : PanZk.Zkvm.NodeLog.Sum} {out : List PanZk.Zkvm.NodeLogSigns.Said} {d : PanZk.Zkvm.NodeLog.Bytes}
    (life : PanZk.Zkvm.NodeLogSigns.Life C PanZk.Zkvm.NodeLogSigns.code PanZk.Zkvm.NodeLogSigns.kind [] out d)
    {n : UInt64} {i i' r r' : PanZk.Zkvm.NodeLogSigns.B32} {v v' : PanZk.Zkvm.NodeLogSigns.Wire}
    (h₁ : PanZk.Zkvm.NodeLogSigns.Said.seal n i r v ∈ out)
    (h₂ : PanZk.Zkvm.NodeLogSigns.Said.seal n i' r' v' ∈ out) :
    PanZk.Zkvm.HonestCoresC.decideSignsOnce
      (PanZk.Zkvm.HonestCoresCSound.Out (PanZk.Zkvm.HonestCoresCSound.encSignsOnce floor cand recs)) =
      PanZk.Zkvm.HonestCoresCSound.modelSignsOnce floor cand recs ∧
    (i = i' ∧ r = r' ∧ v = v') :=
  ⟨PanZk.Zkvm.HonestCoresCSound.decideSignsOnce_eq_model floor cand recs hFloor hcRun hcH hcRnd hRecs hLen,
   PanZk.Zkvm.NodeLogSigns.one_anchor_a_number life h₁ h₂⟩

/-- Invariant of an honest `walWrite` log: every entry `(p, m)` stands at `p = place m`, and at
most one message occupies any place `p`. -/
def WalOnePerPlace {Place Msg : Type} (place : Msg → Place) (r : List (Place × Msg)) : Prop :=
  (∀ e ∈ r, e.1 = place e.2) ∧
  (∀ p m₁ m₂, (p, m₁) ∈ r → (p, m₂) ∈ r → m₁ = m₂)

private theorem walMemBool_iff_mem {Place Msg : Type} [DecidableEq Place] [DecidableEq Msg]
    (p : Place) (m : Msg) : (r : List (Place × Msg)) → (walMemBool p m r = true ↔ (p, m) ∈ r)
  | [] => by simp [walMemBool]
  | (k, v) :: tl => by
    simp only [walMemBool, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, Prod.mk.injEq]
    rw [walMemBool_iff_mem p m tl]
    constructor
    · rintro (⟨rfl, rfl⟩ | h)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr h
    · rintro (⟨rfl, rfl⟩ | h)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr h

private theorem walLookup_none_iff {Place Msg : Type} [DecidableEq Place] (p : Place) :
    (r : List (Place × Msg)) → (walLookup r p = none ↔ ∀ m, (p, m) ∉ r)
  | [] => by simp [walLookup]
  | (k, v) :: tl => by
    unfold walLookup
    by_cases hkp : k = p
    · subst hkp
      simp only [↓reduceIte, reduceCtorEq, false_iff]
      intro hAll
      exact hAll v (.head _)
    · simp only [hkp, ↓reduceIte, walLookup_none_iff p tl, List.mem_cons, Prod.mk.injEq]
      constructor
      · intro h m hm
        rcases hm with ⟨ hpk, _⟩ | htl
        · exact hkp hpk.symm
        · exact h m htl
      · intro h m htl
        exact h m (Or.inr htl)

theorem walWrite_singleton_onePerPlace {Place Msg : Type} (place : Msg → Place) (m : Msg) :
    WalOnePerPlace place [(place m, m)] := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | h
    · rfl
    · nomatch h
  · intro _ _ _ h₁ h₂
    rcases List.mem_cons.mp h₁ with e₁ | h₁'
    · rcases List.mem_cons.mp h₂ with e₂ | h₂'
      · exact (Prod.mk.inj e₁).2.trans (Prod.mk.inj e₂).2.symm
      · nomatch h₂'
    · nomatch h₁'

theorem walWrite_preserves_onePerPlace {Place Msg : Type} [DecidableEq Place] [DecidableEq Msg]
    (place : Msg → Place) {r : List (Place × Msg)} (hInv : WalOnePerPlace place r) (m : Msg) :
    WalOnePerPlace place (walWrite place r m).1 := by
  unfold walWrite
  cases hL : walLookup r (place m) with
  | some _ => exact hInv
  | none =>
    have hNot := (walLookup_none_iff (place m) r).mp hL
    refine ⟨fun e he => ?_, fun p m₁ m₂ h₁ h₂ => ?_⟩
    · rcases List.mem_cons.mp he with rfl | htl
      · rfl
      · exact hInv.1 e htl
    · rcases List.mem_cons.mp h₁ with he₁ | ht₁ <;> rcases List.mem_cons.mp h₂ with he₂ | ht₂
      · injection he₁ with _ hm₁; injection he₂ with _ hm₂; exact hm₁.trans hm₂.symm
      · injection he₁ with hp _; subst hp; exact absurd ht₂ (hNot m₂)
      · injection he₂ with hp _; subst hp; exact absurd ht₁ (hNot m₁)
      · exact hInv.2 p m₁ m₂ ht₁ ht₂

theorem walOnePerPlace_no_conflict {Place Msg : Type} [DecidableEq Place] [DecidableEq Msg]
    {place : Msg → Place} {r : List (Place × Msg)} (hInv : WalOnePerPlace place r)
    {m₁ m₂ : Msg} (hSame : place m₁ = place m₂) (hDiff : m₁ ≠ m₂) :
    !(walMemBool (place m₁) m₁ r && walMemBool (place m₂) m₂ r) = true := by
  by_cases h1 : walMemBool (place m₁) m₁ r = true
  · by_cases h2 : walMemBool (place m₂) m₂ r = true
    · have hm₁ := (walMemBool_iff_mem (place m₁) m₁ r).mp h1
      have hm₂ := (walMemBool_iff_mem (place m₂) m₂ r).mp h2
      rw [← hSame] at hm₂
      exact absurd (hInv.2 (place m₁) m₁ m₂ hm₁ hm₂) hDiff
    · simp [h1, h2]
  · simp [h1]

/-- A quorum certificate over `N_seats` seats carrying distinct `(seat, signature)` pairs. -/
structure AnchorCert (N_seats : Nat) (Sig : Type) where
  vote : AnchorVote
  sigs : List (Fin N_seats × Sig)
  deriving DecidableEq, Repr

/-- Decidable certificate check: `quorum_k` distinct seats signed `cert.vote`. -/
def verifyAnchorCert {KCoins N_seats : Nat} {PK SK Sig : Type}
    (S : SigScheme KCoins PK SK AnchorVote Sig) (pks : Fin N_seats → PK) (quorum_k : Nat)
    (cert : AnchorCert N_seats Sig) : Bool :=
  decide (quorum_k ≤ cert.sigs.length) &&
  decide ((cert.sigs.map Prod.fst).Nodup) &&
  cert.sigs.all (fun p => S.verify (pks p.1) cert.vote p.2)

/-- Look up the signature attached to `seat` inside `cert.sigs`. -/
def findSeatSig {N_seats : Nat} {Sig : Type} (seat : Fin N_seats) :
    List (Fin N_seats × Sig) → Option Sig
  | [] => none
  | (j, σ) :: tl => if j = seat then some σ else findSeatSig seat tl

private theorem findSeatSig_some_of_mem_fst {N_seats : Nat} {Sig : Type} (seat : Fin N_seats) :
    ∀ (sigs : List (Fin N_seats × Sig)),
      seat ∈ sigs.map Prod.fst →
      ∃ σ, findSeatSig seat sigs = some σ ∧ (seat, σ) ∈ sigs
  | [], h => nomatch h
  | (j, σ) :: tl, h => by
    unfold findSeatSig
    by_cases hjs : j = seat
    · subst hjs
      exact ⟨σ, by simp, .head _⟩
    · simp only [hjs, ↓reduceIte]
      rcases List.mem_cons.mp h with heq | htl
      · exact absurd heq.symm hjs
      · obtain ⟨σ', hF, hM⟩ := findSeatSig_some_of_mem_fst seat tl htl
        exact ⟨σ', hF, .tail _ hM⟩

private theorem countBadFin_mem_ge_length {N : Nat} :
    ∀ (xs : List (Fin N)), xs.Nodup → xs.length ≤ countBadFin N (fun v => memBool v xs)
  | [], _ => Nat.zero_le _
  | x :: tl, hnd => by
    obtain ⟨hxNot, hndTl⟩ := List.nodup_cons.mp hnd
    have ih := countBadFin_mem_ge_length tl hndTl
    have hDiff : countBadFin N (fun v => memBool v tl) + 1 ≤
        countBadFin N (fun v => memBool v (x :: tl)) := by
      unfold countBadFin countBad
      dsimp only [id_eq]
      have hSplit :
          qsum N (fun v => if memBool v (x :: tl) then 1 else 0) =
          qsum N (fun v => if memBool v tl then 1 else 0) +
          qsum N (fun v => if v == x then 1 else 0) := by
        rw [← qsum_add]
        apply qsum_congr; intro v
        dsimp only [id_eq, memBool]
        by_cases hvx : v = x
        · subst hvx
          have hFalse : memBool v tl = false := (memBool_eq_false_iff v tl).mpr hxNot
          simp [hFalse]
        · simp [hvx]
      have hOne : 1 ≤ qsum N (fun v => if v == x then 1 else 0) := by
        have hPart := qsum_fiber_partition 1 N
          (fun _ => x) (fun _ => 1)
        simp only [qsum_const, Nat.one_mul] at hPart
        have hEq : qsum N (fun v => if v == x then 1 else 0) = 1 := by
          refine Eq.trans ?_ hPart.symm
          apply qsum_congr; intro v
          by_cases hv : x = v
          · subst hv; simp
          · have hne : (v == x) = false := beq_eq_false_iff_ne.mpr (fun e => hv e.symm)
            simp [hv, hne]
        omega
      omega
    simp only [List.length_cons]
    omega

/-- **Constructive General `(N_seats, f, quorum_k)` BFT Quorum Intersection
(`quorum_intersection_honest_seat`):**
Whenever `countBadFin N_seats isCorrupt ≤ f` and `N_seats + f < 2 * quorum_k`, any two valid
certificates `cert₁, cert₂` share a constructively located honest seat `v* : Fin N_seats`
(`isCorrupt v* = false`) holding verifying signatures on both `cert₁.vote` and `cert₂.vote`
(zero `Classical.choice`). -/
theorem quorum_intersection_honest_seat {KCoins N_seats : Nat} {PK SK Sig : Type}
    (S : SigScheme KCoins PK SK AnchorVote Sig) (pks : Fin N_seats → PK)
    (isCorrupt : Fin N_seats → Bool) (f quorum_k : Nat)
    (hCorrupt : countBadFin N_seats isCorrupt ≤ f)
    (hQuorum : N_seats + f < 2 * quorum_k)
    (cert₁ cert₂ : AnchorCert N_seats Sig)
    (hV₁ : verifyAnchorCert S pks quorum_k cert₁ = true)
    (hV₂ : verifyAnchorCert S pks quorum_k cert₂ = true) :
    ∃ (vStar : Fin N_seats) (σ₁ σ₂ : Sig),
      isCorrupt vStar = false ∧
      findSeatSig vStar cert₁.sigs = some σ₁ ∧
      findSeatSig vStar cert₂.sigs = some σ₂ ∧
      S.verify (pks vStar) cert₁.vote σ₁ = true ∧
      S.verify (pks vStar) cert₂.vote σ₂ = true := by
  unfold verifyAnchorCert at hV₁ hV₂
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hV₁ hV₂
  obtain ⟨⟨hq₁, hnd₁⟩, hall₁⟩ := hV₁
  obtain ⟨⟨hq₂, hnd₂⟩, hall₂⟩ := hV₂
  let q₁ := cert₁.sigs.map Prod.fst
  let q₂ := cert₂.sigs.map Prod.fst
  let pred : Fin N_seats → Bool := fun v => !isCorrupt v && memBool v q₁ && memBool v q₂
  cases hFind : findFin? N_seats pred with
  | some vStar =>
    have hPred := findFin?_some hFind
    dsimp only [pred] at hPred
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hPred
    obtain ⟨⟨hHon, hm₁⟩, hm₂⟩ := hPred
    obtain ⟨σ₁, hf₁, hIn₁⟩ := findSeatSig_some_of_mem_fst vStar cert₁.sigs
      ((memBool_eq_true_iff vStar q₁).mp hm₁)
    obtain ⟨σ₂, hf₂, hIn₂⟩ := findSeatSig_some_of_mem_fst vStar cert₂.sigs
      ((memBool_eq_true_iff vStar q₂).mp hm₂)
    exact ⟨vStar, σ₁, σ₂, hHon, hf₁, hf₂, hall₁ _ hIn₁, hall₂ _ hIn₂⟩
  | none =>
    exfalso
    have hNone := findFin?_none hFind
    have hLen₁ : quorum_k ≤ countBadFin N_seats (fun v => memBool v q₁) :=
      Nat.le_trans (by simpa [q₁] using hq₁) (countBadFin_mem_ge_length q₁ hnd₁)
    have hLen₂ : quorum_k ≤ countBadFin N_seats (fun v => memBool v q₂) :=
      Nat.le_trans (by simpa [q₂] using hq₂) (countBadFin_mem_ge_length q₂ hnd₂)
    have hPoint : ∀ v : Fin N_seats,
        (if memBool v q₁ then 1 else 0) + (if memBool v q₂ then 1 else 0) ≤
        1 + (if isCorrupt v then 1 else 0) := by
      intro v
      have hv0 := hNone v
      dsimp only [pred] at hv0
      cases hc : isCorrupt v <;> cases h1 : memBool v q₁ <;> cases h2 : memBool v q₂ <;>
        simp_all
    have hSum := qsum_le_qsum hPoint
    rw [qsum_add, qsum_add, qsum_const N_seats 1, Nat.mul_one] at hSum
    unfold countBadFin countBad at hLen₁ hLen₂ hCorrupt
    dsimp only [id_eq] at hLen₁ hLen₂ hCorrupt
    omega

/-- Constructive unlogged-forgery witness extractor from two conflicting quorum certificates against
the honest committee's `SignsOnce` WAL state `recs`. -/
def extractForgedFromCerts {KCoins N_seats : Nat} (hN : 0 < N_seats) {PK SK Sig : Type}
    (S : SigScheme KCoins PK SK AnchorVote Sig) (pks : Fin N_seats → PK)
    (isCorrupt : Fin N_seats → Bool) (recs : Fin N_seats → List (SeatPlace × AnchorVote))
    (cert₁ cert₂ : AnchorCert N_seats Sig) : Fin N_seats × AnchorVote × Sig :=
  let q₁ := cert₁.sigs.map Prod.fst
  let q₂ := cert₂.sigs.map Prod.fst
  match findFin? N_seats (fun v => !isCorrupt v && memBool v q₁ && memBool v q₂) with
  | some vStar =>
    match findSeatSig vStar cert₁.sigs, findSeatSig vStar cert₂.sigs with
    | some σ₁, some σ₂ =>
      if !walMemBool (seatPlace isCorrupt vStar cert₁.vote) cert₁.vote (recs vStar) then
        (vStar, cert₁.vote, σ₁)
      else
        (vStar, cert₂.vote, σ₂)
    | _, _ => (⟨0, hN⟩, cert₁.vote, match cert₁.sigs with | (_, σ) :: _ => σ | [] => S.sign (S.keygen ⟨0, S.kPos⟩).2 cert₁.vote)
  | none =>
    (⟨0, hN⟩, cert₁.vote, match cert₁.sigs with | (_, σ) :: _ => σ | [] => S.sign (S.keygen ⟨0, S.kPos⟩).2 cert₁.vote)

theorem extractForgedFromCerts_isMultiForged {KCoins N_seats : Nat} (hN : 0 < N_seats)
    {PK SK Sig : Type}
    (S : SigScheme KCoins PK SK AnchorVote Sig) (pks : Fin N_seats → PK)
    (isCorrupt : Fin N_seats → Bool) (f quorum_k : Nat)
    (hCorrupt : countBadFin N_seats isCorrupt ≤ f)
    (hQuorum : N_seats + f < 2 * quorum_k)
    (recs : Fin N_seats → List (SeatPlace × AnchorVote))
    (hWal : ∀ j : Fin N_seats, WalOnePerPlace (seatPlace isCorrupt j) (recs j))
    (cert₁ cert₂ : AnchorCert N_seats Sig)
    (hV₁ : verifyAnchorCert S pks quorum_k cert₁ = true)
    (hV₂ : verifyAnchorCert S pks quorum_k cert₂ = true)
    (hSamePlace : cert₁.vote.place = cert₂.vote.place)
    (hConflict : cert₁.vote ≠ cert₂.vote) :
    isMultiForged S (seatPlace isCorrupt) pks
      (recs, extractForgedFromCerts hN S pks isCorrupt recs cert₁ cert₂) = true := by
  unfold extractForgedFromCerts
  let q₁ := cert₁.sigs.map Prod.fst
  let q₂ := cert₂.sigs.map Prod.fst
  cases hF : findFin? N_seats (fun v => !isCorrupt v && memBool v q₁ && memBool v q₂) with
  | none =>
    exfalso
    obtain ⟨v₀, σ₁₀, σ₂₀, hHon₀, hf₁₀, hf₂₀, _, _⟩ :=
      quorum_intersection_honest_seat S pks isCorrupt f quorum_k hCorrupt hQuorum cert₁ cert₂ hV₁ hV₂
    have hNone := findFin?_none hF v₀
    have hIn₁ : v₀ ∈ q₁ := by
      have : ∀ (l : List (Fin N_seats × Sig)), findSeatSig v₀ l = some σ₁₀ → (v₀, σ₁₀) ∈ l := by
        intro l; induction l with
        | nil => intro h; nomatch h
        | cons hd tl ih =>
          unfold findSeatSig
          by_cases h : hd.1 = v₀
          · intro hs; cases hd; dsimp only at h; subst h; simp only [↓reduceIte, Option.some.injEq] at hs; subst hs; exact .head _
          · simp only [h, ↓reduceIte]; intro hs; exact .tail _ (ih hs)
      exact List.mem_map_of_mem (this cert₁.sigs hf₁₀)
    have hIn₂ : v₀ ∈ q₂ := by
      have : ∀ (l : List (Fin N_seats × Sig)), findSeatSig v₀ l = some σ₂₀ → (v₀, σ₂₀) ∈ l := by
        intro l; induction l with
        | nil => intro h; nomatch h
        | cons hd tl ih =>
          unfold findSeatSig
          by_cases h : hd.1 = v₀
          · intro hs; cases hd; dsimp only at h; subst h; simp only [↓reduceIte, Option.some.injEq] at hs; subst hs; exact .head _
          · simp only [h, ↓reduceIte]; intro hs; exact .tail _ (ih hs)
      exact List.mem_map_of_mem (this cert₂.sigs hf₂₀)
    have hM₁ := (memBool_eq_true_iff v₀ q₁).mpr hIn₁
    have hM₂ := (memBool_eq_true_iff v₀ q₂).mpr hIn₂
    simp [hHon₀, hM₁, hM₂] at hNone
  | some vStar =>
    have hPred := findFin?_some hF
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hPred
    obtain ⟨⟨hHon, hm₁⟩, hm₂⟩ := hPred
    obtain ⟨σ₁, hf₁, hIn₁⟩ := findSeatSig_some_of_mem_fst vStar cert₁.sigs
      ((memBool_eq_true_iff vStar q₁).mp hm₁)
    obtain ⟨σ₂, hf₂, hIn₂⟩ := findSeatSig_some_of_mem_fst vStar cert₂.sigs
      ((memBool_eq_true_iff vStar q₂).mp hm₂)
    unfold verifyAnchorCert at hV₁ hV₂
    simp only [Bool.and_eq_true, List.all_eq_true] at hV₁ hV₂
    have hv₁ := hV₁.2 _ hIn₁
    have hv₂ := hV₂.2 _ hIn₂
    dsimp only [q₁, q₂] at hF ⊢
    rw [hF]
    dsimp only
    rw [hf₁, hf₂]
    have hNoBoth := walOnePerPlace_no_conflict (hWal vStar)
      (seatPlace_honest_same hHon hSamePlace) hConflict
    cases hW₁ : walMemBool (seatPlace isCorrupt vStar cert₁.vote) cert₁.vote (recs vStar)
    · simp [isMultiForged, hW₁, hv₁]
    · rw [hW₁] at hNoBoth
      have hW₂ : walMemBool (seatPlace isCorrupt vStar cert₂.vote) cert₂.vote (recs vStar) = false := by
        cases h2 : walMemBool (seatPlace isCorrupt vStar cert₂.vote) cert₂.vote (recs vStar)
        · rfl
        · rw [h2] at hNoBoth; cases hNoBoth
      simp [isMultiForged, hW₁, hW₂, hv₂]

/-! ### L1 Settlement Soundness & Multi-Asset Value Conservation Weld -/

/-- Valid conservation-preserving `SolanaSquared` kernel execution from `preState` to `postRoot`
establishing `applyAll`, `Ideal.Run` (`nobody_else_debits`), `AllHomed`, and exact multi-asset
zero-inflation value conservation: of every asset the accounts have what they had, what the entries taken in brought and less what the exits `es` take; and of each that the
state's vault counts, that is what the vault's balance changed by. -/
def ValidConservingBatch (H : Comp) (Q : Asked) (P : Permutation)
    (cfgDeposits : List PanZk.Zkvm.SolanaSquared.Deposit) (inst : Dg)
    (preState : L2State) (ds es : List Crossing) (nActs : Word) (postRoot : Dg) : Prop :=
  ∃ (acts : List (PanZk.Zkvm.SolanaSquared.Action Seal)) (s' : L2State),
    let cfg := bookCfg H Q cfgDeposits
    let be  := closedBackend H Q P inst
    applyAll cfg be preState acts = some s' ∧
    rootOf H s' = postRoot ∧
    w64 acts.length = nActs ∧
    acts.flatMap PanZk.Zkvm.SolanaSquared.Book.exitsOf = es.map (fun e => e.pays H) ∧
    Ideal.Run (fun st a k => Agreed cfg be st k a) L2State.ideal cfg be preState acts s' ∧
    AllHomed cfg be s' ∧
    ∀ asset : Asset, (cfg.counted asset = true → supply s' asset - supply preState asset = net s'.vault asset - net preState.vault asset) ∧
      supply s' asset = supply preState asset + PanZk.Zkvm.PrivateL3.paidIn cfg preState.inbox s'.inbox asset - net (PanZk.Zkvm.SolanaSquared.amounts (es.map fun e => e.pays H)) asset

/-- **Closed Step-Book Settlement + Multi-Asset Value Conservation Bridge
(`closedStep_imp_validConservingBatch_or_broken`):**
Composing `bookCfg_ok`, `closed_settles_on_l1`, and `every_run_is_ideal`, any `ClosedStep` from a
valid `preState` either yields a full `ValidConservingBatch` (preserving `Ideal.Run`, `AllHomed`,
and multi-asset conservation across every `asset : Asset`) or exhibits a located `Broken H Q` event. -/
theorem closedStep_imp_validConservingBatch_or_broken
    (H : Comp) (Q : Asked) (P : Permutation)
    (cfgDeposits : List PanZk.Zkvm.SolanaSquared.Deposit) (inst : Dg)
    (preState : L2State) (ds es : List Crossing) (nActs : Word) (postRoot : Dg)
    (hGood : PanZk.Zkvm.SolanaSquared.Book.Good preState)
    (hHomed : AllHomed (bookCfg H Q cfgDeposits) (closedBackend H Q P inst) preState)
    (hStateIn : PanZk.Zkvm.SolanaSquared.Book.StateIn H Q preState)
    (hRootIn : PanZk.Zkvm.SolanaSquared.Book.RootIn H Q preState)
    (hNextDep : NextDeposits H Q (bookCfg H Q cfgDeposits) preState.inbox ds)
    (hd : ChainIn H Q Dg.zero (inBlocks ds))
    (he : ChainIn H Q Dg.zero (outBlocks es))
    (hClosed : ClosedStep H Q P (rootOf H preState) inst postRoot
      (nActs :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)))) :
    Broken H Q ∨ ValidConservingBatch H Q P cfgDeposits inst preState ds es nActs postRoot := by
  by_cases hBr : Broken H Q
  · exact Or.inl hBr
  · have hBc := bookCfg_ok hBr cfgDeposits
    rcases closed_settles_on_l1 hBc hd he hClosed hGood hStateIn hRootIn rfl hNextDep with
      hBr' | ⟨acts, s', hApp, hRoot', hLen, hEx, _⟩
    · exact Or.inl hBr'
    · obtain ⟨hIdeal, hHomed', hCons⟩ := every_run_is_ideal acts hApp hHomed
      exact Or.inr ⟨acts, s', hApp, hRoot', hLen, hEx, hIdeal, hHomed', fun a => ⟨hCons a, by rw [← hEx]; exact (PanZk.Zkvm.PrivateL3.supply_gains a acts hApp).2⟩⟩

/-- Round-by-round Fiat–Shamir L1 batch verifier specification over `roTwoSpec Q_fs R_fs`. -/
structure L1RbrVerifier (Proof Q_fs : Type) (R_fs : Nat) (P : Permutation) where
  rPos     : 0 < R_fs
  d_rbr    : Nat
  rbrBad   : Q_fs → Fin R_fs → Bool
  degBound : ∀ x : Q_fs, countBadFin R_fs (rbrBad x) ≤ d_rbr
  accepts  : RoTable (Dg × Dg) R256 → RoTable Q_fs R_fs →
             Proof → Dg → Dg → Dg → Word → List Crossing → List Crossing → Bool
  rbrSound : ∀ (tab_ro : RoTable (Dg × Dg) R256) (tab_fs : RoTable Q_fs R_fs)
    (π : Proof) (pre inst post : Dg) (nActs : Word) (ds es : List Crossing),
    accepts tab_ro tab_fs π pre inst post nActs ds es = true →
    let H := compOfRoTable tab_ro
    let Q := askedOfRoTable tab_ro
    roRbrHit rbrBad tab_fs = true ∨
    ClosedStep H Q P pre inst post
      (nActs :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words)))

/-- Adversary output attempting to break SolanaSquared safety or anchor finality. -/
structure SafetyAttempt (N_seats : Nat) (Sig Proof : Type) where
  cert₁    : AnchorCert N_seats Sig
  cert₂    : AnchorCert N_seats Sig
  proofOpt : Option (Proof × List Crossing × List Crossing × Word × Dg)

/-- Settled L1 context against which an adversary attempts an invalid or non-conserving batch. -/
structure SettledBatchContext where
  P           : Permutation
  cfgDeposits : List PanZk.Zkvm.SolanaSquared.Deposit
  inst        : Dg
  preState    : L2State
  good        : PanZk.Zkvm.SolanaSquared.Book.Good preState

/-- Top-level `BadSafety` predicate on an execution of `RO ⊕ₒ Sign ⊕ₒ KemRelease ⊕ₒ SvmHost`:
holds if the adversary EITHER:
1. Finalizes two conflicting `quorum_k`-certified anchors at the same `(run, seq, round)` place; OR
2. Submits an L1-accepted batch proof `(π, ds, es, nActs, postRoot)` from a hashed settled state
   `ctx.preState` that fails to correspond to any valid multi-asset-conserving `Ideal.Run` batch! -/
def BadSafetyProp {KCoins N_seats : Nat} {PK SK Sig Proof Q_fs : Type} {R_fs : Nat}
    (S : SigScheme KCoins PK SK AnchorVote Sig) (pks : Fin N_seats → PK) (quorum_k : Nat)
    (ctx : SettledBatchContext) (V : L1RbrVerifier Proof Q_fs R_fs ctx.P)
    (tab_ro : RoTable (Dg × Dg) R256) (tab_fs : RoTable Q_fs R_fs)
    (out : SafetyAttempt N_seats Sig Proof) : Prop :=
  (verifyAnchorCert S pks quorum_k out.cert₁ = true ∧
   verifyAnchorCert S pks quorum_k out.cert₂ = true ∧
   out.cert₁.vote.place = out.cert₂.vote.place ∧
   out.cert₁.vote ≠ out.cert₂.vote) ∨
  (∃ (π : Proof) (ds es : List Crossing) (nActs : Word) (postRoot : Dg),
    out.proofOpt = some (π, ds, es, nActs, postRoot) ∧
    let H := compOfRoTable tab_ro
    let Q := askedOfRoTable tab_ro
    AllHomed (bookCfg H Q ctx.cfgDeposits) (closedBackend H Q ctx.P ctx.inst) ctx.preState ∧
    PanZk.Zkvm.SolanaSquared.Book.StateIn H Q ctx.preState ∧
    PanZk.Zkvm.SolanaSquared.Book.RootIn H Q ctx.preState ∧
    NextDeposits H Q (bookCfg H Q ctx.cfgDeposits) ctx.preState.inbox ds ∧
    ChainIn H Q Dg.zero (inBlocks ds) ∧
    ChainIn H Q Dg.zero (outBlocks es) ∧
    V.accepts tab_ro tab_fs π (rootOf H ctx.preState) ctx.inst postRoot nActs ds es = true ∧
    ¬ ValidConservingBatch H Q ctx.P ctx.cfgDeposits ctx.inst ctx.preState ds es nActs postRoot)

/-- Re-associate `RO ⊕ₒ Sign ⊕ₒ (KemRelease ⊕ₒ SvmHost)` to `Sign ⊕ₒ (RO ⊕ₒ (KemRelease ⊕ₒ SvmHost))`
via a `CartesianLens` while tracking the honest seats' `walWrite` log in syntax so corrupt-seat
compromise or equivocation extraction produces a direct `multiSignSpec` forgery tuple. -/
def swapRoAndSignLens {Q_fs : Type} {R_fs N_seats : Nat} {Msg Sig : Type}
    {M_slots SCoins : Nat} {DK CT Key HostAsk HostAns : Type} :
    CartesianLens
      (solanaSquaredOracleSpec Q_fs R_fs N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns)
      (multiSignSpec N_seats Msg Sig ⊕ₒ
        (roTwoSpec Q_fs R_fs ⊕ₒ multiKemSpec M_slots SCoins DK CT Key ⊕ₒ svmHostSpec HostAsk HostAns)) where
  onDom
    | .inl r              => .inr (.inl r)
    | .inr (.inl s)       => .inl s
    | .inr (.inr rest)    => .inr (.inr rest)
  askMap
    | .inl _, q           => q
    | .inr (.inl _), q    => q
    | .inr (.inr _), q    => q
  ansMap
    | .inl _, _, y        => y
    | .inr (.inl _), _, y => y
    | .inr (.inr _), _, y => y
  ansInv
    | .inl _, _, y        => y
    | .inr (.inl _), _, y => y
    | .inr (.inr _), _, y => y
  left_inv  := fun d _ _ => by cases d with | inl _ => rfl | inr d2 => cases d2 <;> rfl
  right_inv := fun d _ _ => by cases d with | inl _ => rfl | inr d2 => cases d2 <;> rfl

/-- Syntax-tree WAL mirror converting an adversary returning `SafetyAttempt` into a multi-key
`SignsOnce` forgery adversary `OracleComp (multiSignSpec N_seats AnchorVote Sig ⊕ₒ auxSpec) (Fin N_seats × AnchorVote × Sig)`. -/
def trackWalAndExtractAux {KCoins N_seats : Nat} (hN : 0 < N_seats)
    {PK SK Sig Proof : Type} {auxSpec : OracleSpec} [DecidableEq Sig]
    (S : SigScheme KCoins PK SK AnchorVote Sig) (pks : Fin N_seats → PK)
    (isCorrupt : Fin N_seats → Bool) :
    (Fin N_seats → List (SeatPlace × AnchorVote)) →
    OracleComp (multiSignSpec N_seats AnchorVote Sig ⊕ₒ auxSpec) (SafetyAttempt N_seats Sig Proof) →
    OracleComp (multiSignSpec N_seats AnchorVote Sig ⊕ₒ auxSpec) (Fin N_seats × AnchorVote × Sig)
  | recs, .pure out =>
    .pure (extractForgedFromCerts hN S pks isCorrupt recs out.cert₁ out.cert₂)
  | recs, .query (.inr dom) ask cont =>
    .query (.inr dom) ask (fun ans => trackWalAndExtractAux hN S pks isCorrupt recs (cont ans))
  | recs, .query (.inl ()) (j, m) cont =>
    let (rj', _) := walWrite (seatPlace isCorrupt j) (recs j) m
    let recs' : Fin N_seats → List (SeatPlace × AnchorVote) :=
      fun i => if i = j then rj' else recs i
    .query (.inl ()) (j, m) (fun resp => trackWalAndExtractAux hN S pks isCorrupt recs' (cont resp))

/-- Top-level `SignsOnce` forgery adversary extracted from any 4-oracle `solanaSquaredOracleSpec`
adversary `A`. -/
def safetyForgeryExtractor {KCoins N_seats : Nat} (hN : 0 < N_seats)
    {PK SK Sig Proof Q_fs : Type} {R_fs M_slots SCoins : Nat}
    {DK CT Key HostAsk HostAns : Type} [DecidableEq Sig]
    (S : SigScheme KCoins PK SK AnchorVote Sig)
    (isCorrupt : Fin N_seats → Bool)
    (A : (Fin N_seats → PK) →
      OracleComp
        (solanaSquaredOracleSpec Q_fs R_fs N_seats AnchorVote Sig M_slots SCoins DK CT Key HostAsk HostAns)
        (SafetyAttempt N_seats Sig Proof))
    (pks : Fin N_seats → PK) :
    OracleComp
      (multiSignSpec N_seats AnchorVote Sig ⊕ₒ
        (roTwoSpec Q_fs R_fs ⊕ₒ multiKemSpec M_slots SCoins DK CT Key ⊕ₒ svmHostSpec HostAsk HostAns))
      (Fin N_seats × AnchorVote × Sig) :=
  trackWalAndExtractAux hN S pks isCorrupt (fun _ => [])
    ((A pks).liftLens swapRoAndSignLens.toLens)

/-- Auxiliary handler for `(RO_hash ⊕ₒ RO_fs) ⊕ₒ (KemRelease ⊕ₒ SvmHost)`. -/
def safetyAuxHandler {Q_fs : Type} [DecidableEq Q_fs] {R_fs : Nat} (hR_fs : 0 < R_fs)
    (q_RO q_fs : Nat) {M_slots SCoins : Nat} {DK CT Key HostAsk HostAns St_kh : Type}
    (H_kh : StatefulHandler (multiKemSpec M_slots SCoins DK CT Key ⊕ₒ svmHostSpec HostAsk HostAns) St_kh) :
    StatefulHandler
      (roTwoSpec Q_fs R_fs ⊕ₒ multiKemSpec M_slots SCoins DK CT Key ⊕ₒ svmHostSpec HostAsk HostAns)
      ((LazyRoState (Dg × Dg) R256 × LazyRoState Q_fs R_fs) × St_kh) :=
  StatefulHandler.sum
    (StatefulHandler.sum (lazyRoHandler r256_pos q_RO) (lazyRoHandler hR_fs q_fs))
    H_kh

private theorem qsum_mul_right (n c : Nat) :
    ∀ l : Fin n → Nat, qsum n l * c = qsum n (fun i => l i * c) := by
  induction n with
  | zero => intro _; simp [qsum]
  | succ m ih => intro l; simp only [qsum, Nat.add_mul, ih (fun i => l i.castSucc)]

private theorem qsum_swap (A' B' : Nat) :
    ∀ g : Fin A' → Fin B' → Nat,
      qsum A' (fun a => qsum B' (fun b => g a b)) =
      qsum B' (fun b => qsum A' (fun a => g a b)) := by
  induction B' with
  | zero => intro _; simp [qsum_const]
  | succ B'' ih => intro g; simp only [qsum]; rw [qsum_add, ih (fun a b => g a b.castSucc)]

/-- Stateful handler for `multiSignSpec N_seats AnchorVote Sig` driven by `walWrite` at each seat's
own places (`seatPlace`): an honest seat signs one vote at a `(run, seq, round)`, a corrupt seat signs
whatever it is asked. It matches `runMultiSignsOnce` identically. -/
def multiSignsOnceHandler {KCoins N_seats : Nat} {PK SK Sig : Type}
    (S : SigScheme KCoins PK SK AnchorVote Sig) (isCorrupt : Fin N_seats → Bool) :
    StatefulHandler (multiSignSpec N_seats AnchorVote Sig)
      ((Fin N_seats → SK) × (Fin N_seats → List (SeatPlace × AnchorVote))) where
  coins    := powCoins KCoins N_seats
  coinsPos := powCoins_pos S.kPos N_seats
  init     := fun kTuple =>
    (fun j => (S.keygen (tupleGet kTuple j)).2, fun _ => [])
  handle   := fun (sks, recs) () (j, m) =>
    let (rj', ok) := walWrite (seatPlace isCorrupt j) (recs j) m
    let recs' : Fin N_seats → List (SeatPlace × AnchorVote) :=
      fun i => if i = j then rj' else recs i
    let resp : Option Sig := if ok then some (S.sign (sks j) m) else none
    ((sks, recs'), resp)

/-- Execute `A` in the full 4-oracle `RO ⊕ₒ Sign ⊕ₒ KemRelease ⊕ₒ SvmHost` game, returning the final
compression `RoTable`, Fiat–Shamir `RoTable`, WAL records, and `SafetyAttempt`. -/
def runFullSafetyGame {KCoins N_seats : Nat} {PK SK Sig Proof Q_fs : Type}
    [DecidableEq Q_fs] {R_fs M_slots SCoins : Nat} (hR_fs : 0 < R_fs)
    {DK CT Key HostAsk HostAns St_kh : Type}
    (S : SigScheme KCoins PK SK AnchorVote Sig) (isCorrupt : Fin N_seats → Bool) (q_RO q_fs : Nat)
    (H_kh : StatefulHandler (multiKemSpec M_slots SCoins DK CT Key ⊕ₒ svmHostSpec HostAsk HostAns) St_kh)
    (A : (Fin N_seats → PK) →
      OracleComp
        (solanaSquaredOracleSpec Q_fs R_fs N_seats AnchorVote Sig M_slots SCoins DK CT Key HostAsk HostAns)
        (SafetyAttempt N_seats Sig Proof))
    (kTuple : Fin (powCoins KCoins N_seats))
    (auxCoin : Fin ((safetyAuxHandler (Q_fs := Q_fs) hR_fs q_RO q_fs H_kh).coins)) :
    RoTable (Dg × Dg) R256 × RoTable Q_fs R_fs ×
      (Fin N_seats → List (SeatPlace × AnchorVote)) × SafetyAttempt N_seats Sig Proof :=
  let pks : Fin N_seats → PK := fun j => (S.keygen (tupleGet kTuple j)).1
  let H_ro := StatefulHandler.sum (lazyRoHandler r256_pos q_RO) (lazyRoHandler hR_fs q_fs)
  let H_sign := multiSignsOnceHandler S isCorrupt
  let H_full := StatefulHandler.sum H_ro (StatefulHandler.sum H_sign H_kh)
  let pAux := finProdSplit auxCoin
  let st₀ := (H_ro.init pAux.1, (H_sign.init kTuple, H_kh.init pAux.2))
  let ((stRo', (stSign', _)), out) := H_full.runFrom st₀ (A pks)
  (stRo'.1.tab, stRo'.2.tab, stSign'.2, out)

open Classical in
/-- Probability `Pr[BadSafety]` over the full 4-oracle `RO ⊕ₒ Sign ⊕ₒ KemRelease ⊕ₒ SvmHost` experiment. -/
noncomputable def badSafetyProb {KCoins N_seats : Nat} {PK SK Sig Proof Q_fs : Type}
    [DecidableEq Q_fs] {R_fs M_slots SCoins : Nat}
    {DK CT Key HostAsk HostAns St_kh : Type}
    (S : SigScheme KCoins PK SK AnchorVote Sig) (isCorrupt : Fin N_seats → Bool) (quorum_k : Nat)
    (ctx : SettledBatchContext) (V : L1RbrVerifier Proof Q_fs R_fs ctx.P)
    (q_RO q_fs : Nat)
    (H_kh : StatefulHandler (multiKemSpec M_slots SCoins DK CT Key ⊕ₒ svmHostSpec HostAsk HostAns) St_kh)
    (A : (Fin N_seats → PK) →
      OracleComp
        (solanaSquaredOracleSpec Q_fs R_fs N_seats AnchorVote Sig M_slots SCoins DK CT Key HostAsk HostAns)
        (SafetyAttempt N_seats Sig Proof)) : QProb :=
  let H_aux := safetyAuxHandler V.rPos q_RO q_fs H_kh
  let C_tot := powCoins KCoins N_seats * H_aux.coins
  { num := countBadFin C_tot fun ω =>
      let (kTuple, auxCoin) := finProdSplit ω
      let pks := fun j => (S.keygen (tupleGet kTuple j)).1
      let (tab_ro, tab_fs, _, out) := runFullSafetyGame V.rPos S isCorrupt q_RO q_fs H_kh A kTuple auxCoin
      decide (BadSafetyProp S pks quorum_k ctx V tab_ro tab_fs out)
    den := C_tot
    denPos := Nat.mul_pos (powCoins_pos S.kPos N_seats) H_aux.coinsPos }

private theorem trackWalAndExtractAux_simulates {KCoins N_seats : Nat} (hN : 0 < N_seats)
    {PK SK Sig Proof Q_fs : Type} [DecidableEq Q_fs] [DecidableEq Sig]
    {R_fs M_slots SCoins : Nat} (hR_fs : 0 < R_fs)
    {DK CT Key HostAsk HostAns St_kh : Type}
    (S : SigScheme KCoins PK SK AnchorVote Sig) (pks : Fin N_seats → PK)
    (sks : Fin N_seats → SK) (isCorrupt : Fin N_seats → Bool)
    (q_RO q_fs : Nat)
    (H_kh : StatefulHandler (multiKemSpec M_slots SCoins DK CT Key ⊕ₒ svmHostSpec HostAsk HostAns) St_kh) :
    let H_ro := StatefulHandler.sum (lazyRoHandler r256_pos q_RO) (lazyRoHandler hR_fs q_fs)
    let H_sign := multiSignsOnceHandler S isCorrupt
    let H_full := StatefulHandler.sum H_ro (StatefulHandler.sum H_sign H_kh)
    let H_aux := safetyAuxHandler (Q_fs := Q_fs) hR_fs q_RO q_fs H_kh
    ∀ (c : OracleComp
            (solanaSquaredOracleSpec Q_fs R_fs N_seats AnchorVote Sig M_slots SCoins DK CT Key HostAsk HostAns)
            (SafetyAttempt N_seats Sig Proof))
      (recs : Fin N_seats → List (SeatPlace × AnchorVote))
      (stRo : LazyRoState (Dg × Dg) R256 × LazyRoState Q_fs R_fs)
      (stKh : St_kh),
      (∀ j, WalOnePerPlace (seatPlace isCorrupt j) (recs j)) →
      let fullRes := H_full.runFrom (stRo, ((sks, recs), stKh)) c
      let multiRes := runMultiSignsOnce S (seatPlace isCorrupt) sks H_aux recs (stRo, stKh)
        (trackWalAndExtractAux hN S pks isCorrupt recs (c.liftLens swapRoAndSignLens.toLens))
      (∀ j, WalOnePerPlace (seatPlace isCorrupt j) (fullRes.1.2.1.2 j)) ∧
      multiRes = (fullRes.1.2.1.2,
        extractForgedFromCerts hN S pks isCorrupt fullRes.1.2.1.2 fullRes.2.cert₁ fullRes.2.cert₂) := by
  intro H_ro H_sign H_full H_aux c
  induction c with
  | pure out =>
    intro recs stRo stKh hInv
    exact ⟨hInv, rfl⟩
  | query dom ask cont ih =>
    intro recs stRo stKh hInv
    cases dom with
    | inl rDom =>
      dsimp only [OracleComp.liftLens, swapRoAndSignLens, trackWalAndExtractAux,
        StatefulHandler.runFrom, H_full, StatefulHandler.sum, runMultiSignsOnce, H_aux, safetyAuxHandler]
      exact ih _ recs (H_ro.handle stRo rDom ask).1 stKh hInv
    | inr restDom =>
      cases restDom with
      | inl sDom =>
        cases sDom
        rcases ask with ⟨j, m⟩
        dsimp only [OracleComp.liftLens, swapRoAndSignLens, trackWalAndExtractAux,
          StatefulHandler.runFrom, H_full, StatefulHandler.sum, H_sign, multiSignsOnceHandler,
          runMultiSignsOnce]
        let rj' := (walWrite (seatPlace isCorrupt j) (recs j) m).1
        let ok := (walWrite (seatPlace isCorrupt j) (recs j) m).2
        let recs' : Fin N_seats → List (SeatPlace × AnchorVote) :=
          fun i => if i = j then rj' else recs i
        have hInv' : ∀ i, WalOnePerPlace (seatPlace isCorrupt i) (recs' i) := by
          intro i
          dsimp only [recs']
          by_cases hij : i = j
          · subst hij; simp [rj', walWrite_preserves_onePerPlace (seatPlace isCorrupt i) (hInv i) m]
          · simp [hij, hInv i]
        exact ih (if ok then some (S.sign (sks j) m) else none) recs' stRo stKh hInv'
      | inr khDom =>
        dsimp only [OracleComp.liftLens, swapRoAndSignLens, trackWalAndExtractAux,
          StatefulHandler.runFrom, H_full, StatefulHandler.sum, runMultiSignsOnce, H_aux, safetyAuxHandler]
        exact ih _ recs stRo (H_kh.handle stKh khDom ask).1 hInv

/-- A uniform bound in each outer slice gives the bound for the whole product
space, even when the bad inner coins depend on the outer coin. -/
theorem qprob_le_of_count_mul {n m B D : Nat} (hC : 0 < n * m) (hD : 0 < D)
    {cnt : Fin n → Nat} (h : ∀ i, cnt i * D ≤ B * m) :
    QProb.le ⟨qsum n cnt, n * m, hC⟩ ⟨B, D, hD⟩ := by
  change qsum n cnt * D ≤ B * (n * m)
  rw [qsum_mul_right]
  refine Nat.le_trans (qsum_le_qsum h) ?_
  rw [qsum_const, Nat.mul_left_comm n B]
  exact Nat.le_refl _

/-- **Theorem 1 — Top-Level Safety, Multi-Asset Conservation & Finality (`safety_and_finality`).**
Over the unified 4-oracle model `RO ⊕ₒ Sign ⊕ₒ KemRelease ⊕ₒ SvmHost`, for any adversary `A`
making at most `q_RO` 256-bit Random Oracle queries and `q_fs` Fiat–Shamir challenge queries,
and any `(N_seats, f, quorum_k)` committee (`0 < N_seats`, `corruptCount ≤ f`,
`N_seats + f < 2 * quorum_k`) whose honest seats enforce `HonestCoresC.decideSignsOnce` /
`NodeLogSigns` write-ahead logging, and whose corrupt seats sign every vote the adversary asks of
them, any number at one `(run, seq, round)` (`seatPlace`):
$$\Pr[\text{BadSafety}(A)] \le \frac{q_{\mathrm{RO}}^2}{2^{256}} + q_{\mathrm{fs}} \cdot \varepsilon_{\mathrm{rbr}} + N_{\mathrm{seats}} \cdot \mathsf{Adv}^{\mathrm{EUF\text{-}CMA}}_{\mathsf{Sign}}(\mathcal{B}_{\mathrm{sign}}).$$ -/
theorem safety_and_finality {KCoins N_seats : Nat} (hN : 0 < N_seats)
    {PK SK Sig Proof Q_fs : Type} [DecidableEq Q_fs] [DecidableEq Sig]
    {R_fs M_slots SCoins : Nat}
    {DK CT Key HostAsk HostAns St_kh : Type}
    (S : SigScheme KCoins PK SK AnchorVote Sig)
    (isCorrupt : Fin N_seats → Bool) (f quorum_k : Nat)
    (hCorrupt : countBadFin N_seats isCorrupt ≤ f)
    (hQuorum : N_seats + f < 2 * quorum_k)
    (ctx : SettledBatchContext) (V : L1RbrVerifier Proof Q_fs R_fs ctx.P)
    (q_RO q_fs : Nat)
    (H_kh : StatefulHandler (multiKemSpec M_slots SCoins DK CT Key ⊕ₒ svmHostSpec HostAsk HostAns) St_kh)
    (b : Budget (solanaSquaredOracleSpec Q_fs R_fs N_seats AnchorVote Sig M_slots SCoins DK CT Key HostAsk HostAns))
    (hBudgetRo : b.perDom (.inl (.inl ())) ≤ q_RO)
    (hBudgetFs : b.perDom (.inl (.inr ())) ≤ q_fs)
    (A : (Fin N_seats → PK) →
      OracleComp
        (solanaSquaredOracleSpec Q_fs R_fs N_seats AnchorVote Sig M_slots SCoins DK CT Key HostAsk HostAns)
        (SafetyAttempt N_seats Sig Proof))
    (hw : ∀ pks, WithinBudget b (A pks)) :
    let H_aux := safetyAuxHandler V.rPos q_RO q_fs H_kh
    let B_sign := safetyForgeryExtractor hN S isCorrupt A
    let eps_rbr : QProb := ⟨V.d_rbr, R_fs, V.rPos⟩
    QProb.le
      (badSafetyProb S isCorrupt quorum_k ctx V q_RO q_fs H_kh A)
      (QProb.add
        (QProb.add
          ⟨q_RO * q_RO, R256, r256_pos⟩
          (QProbAux.scaleNat q_fs eps_rbr))
        (QProbAux.scaleNat N_seats
          (reducedSingleEufCmaForgeProb hN S (seatPlace isCorrupt) H_aux B_sign))) := by
  classical
  intro H_aux B_sign eps_rbr
  let K_all := powCoins KCoins N_seats
  let C_ro := powCoins R256 q_RO
  let C_fs := powCoins R_fs q_fs
  let C_kh := H_kh.coins
  let C_tot := K_all * ((C_ro * C_fs) * C_kh)
  have hCtotPos : 0 < C_tot :=
    Nat.mul_pos (powCoins_pos S.kPos N_seats) H_aux.coinsPos
  -- Pointwise decomposition: BadSafety implies Broken_RO ∨ RBR_FS ∨ MultiForged!
  let badRo : Fin C_tot → Bool := fun ω =>
    let (kTuple, auxCoin) := finProdSplit ω
    let (tab_ro, _, _, _) := runFullSafetyGame V.rPos S isCorrupt q_RO q_fs H_kh A kTuple auxCoin
    roZeroHit tab_ro || roCollision tab_ro
  let badFs : Fin C_tot → Bool := fun ω =>
    let (kTuple, auxCoin) := finProdSplit ω
    let (_, tab_fs, _, _) := runFullSafetyGame V.rPos S isCorrupt q_RO q_fs H_kh A kTuple auxCoin
    roRbrHit V.rbrBad tab_fs
  let badForge : Fin C_tot → Bool := fun ω =>
    let (kTuple, auxCoin) := finProdSplit ω
    let pks := fun j => (S.keygen (tupleGet kTuple j)).1
    let sks := fun j => (S.keygen (tupleGet kTuple j)).2
    isMultiForged S (seatPlace isCorrupt) pks
      (runMultiSignsOnce S (seatPlace isCorrupt) sks H_aux (fun _ => []) (H_aux.init auxCoin) (B_sign pks))
  have hPointwise : ∀ ω : Fin C_tot,
      let (kTuple, auxCoin) := finProdSplit ω
      let pks := fun j => (S.keygen (tupleGet kTuple j)).1
      let (tab_ro, tab_fs, _, out) := runFullSafetyGame V.rPos S isCorrupt q_RO q_fs H_kh A kTuple auxCoin
      decide (BadSafetyProp S pks quorum_k ctx V tab_ro tab_fs out) = true →
      (badRo ω || badFs ω || badForge ω) = true := by
    intro ω hBadB
    let kTuple := (finProdSplit ω).1
    let auxCoin := (finProdSplit ω).2
    let pks := fun j => (S.keygen (tupleGet kTuple j)).1
    let sks := fun j => (S.keygen (tupleGet kTuple j)).2
    have hBad : BadSafetyProp S pks quorum_k ctx V
        (runFullSafetyGame V.rPos S isCorrupt q_RO q_fs H_kh A kTuple auxCoin).1
        (runFullSafetyGame V.rPos S isCorrupt q_RO q_fs H_kh A kTuple auxCoin).2.1
        (runFullSafetyGame V.rPos S isCorrupt q_RO q_fs H_kh A kTuple auxCoin).2.2.2 :=
      of_decide_eq_true hBadB
    have hSim := trackWalAndExtractAux_simulates hN V.rPos S pks sks isCorrupt q_RO q_fs H_kh
      (A pks) (fun _ => [])
      ((StatefulHandler.sum (lazyRoHandler r256_pos q_RO) (lazyRoHandler V.rPos q_fs)).init (finProdSplit auxCoin).1)
      (H_kh.init (finProdSplit auxCoin).2)
      (fun _ => by simp [WalOnePerPlace])
    rcases hBad with ⟨hV₁, hV₂, hPl, hNe⟩ |
      ⟨π, ds, es, nActs, postRoot, hOpt, hRest⟩
    · -- Equivocation branch -> MultiForged
      have hForged := extractForgedFromCerts_isMultiForged hN S pks isCorrupt f quorum_k
        hCorrupt hQuorum _ hSim.1 _ _ hV₁ hV₂ hPl hNe
      have hForgeEq : badForge ω = true := by
        exact (congrArg (isMultiForged S (seatPlace isCorrupt) pks) hSim.2).trans hForged
      simp [hForgeEq]
    · -- Invalid / non-conserving batch branch -> RBR_FS ∨ Broken_RO
      dsimp only at hRest
      obtain ⟨hHomed, hStIn, hRtIn, hNd, hd, he, hAcc, hNotValid⟩ := hRest
      rcases V.rbrSound _
        (runFullSafetyGame V.rPos S isCorrupt q_RO q_fs H_kh A kTuple auxCoin).2.1
        π _ ctx.inst postRoot nActs ds es hAcc with hRbr | hClosed
      · have hFsEq : badFs ω = true := hRbr
        simp [hFsEq]
      · rcases closedStep_imp_validConservingBatch_or_broken
          _ _ ctx.P ctx.cfgDeposits ctx.inst ctx.preState ds es nActs postRoot
          ctx.good hHomed hStIn hRtIn hNd hd he hClosed with hBr | hValid
        · have hRoEq : badRo ω = true := broken_compOfRoTable_imp_roBad _ hBr
          simp [hRoEq]
        · exact absurd hValid hNotValid
  -- Bound Pr[BadSafety] ≤ Pr[badRo] + Pr[badFs] + Pr[badForge] on the common denominator C_tot
  have hUnionCount :
      (badSafetyProb S isCorrupt quorum_k ctx V q_RO q_fs H_kh A).num ≤
        countBadFin C_tot badRo + countBadFin C_tot badFs + countBadFin C_tot badForge := by
    have hSub : (badSafetyProb S isCorrupt quorum_k ctx V q_RO q_fs H_kh A).num ≤
        countBadFin C_tot (fun ω => badRo ω || badFs ω || badForge ω) := by
      unfold badSafetyProb countBadFin countBad
      dsimp only [id_eq]
      apply qsum_le_qsum; intro ω
      by_cases h : decide (BadSafetyProp S (fun j => (S.keygen (tupleGet (finProdSplit ω).1 j)).1) quorum_k ctx V
          (runFullSafetyGame V.rPos S isCorrupt q_RO q_fs H_kh A (finProdSplit ω).1 (finProdSplit ω).2).1
          (runFullSafetyGame V.rPos S isCorrupt q_RO q_fs H_kh A (finProdSplit ω).1 (finProdSplit ω).2).2.1
          (runFullSafetyGame V.rPos S isCorrupt q_RO q_fs H_kh A (finProdSplit ω).1 (finProdSplit ω).2).2.2.2) = true
      · rw [ite_eq_left h, ite_eq_left (hPointwise ω h)]; exact Nat.le_refl 1
      · simp [h]
    have hOr1 := countBad_or_le C_tot id (fun ω => badRo ω || badFs ω) badForge
    have hOr2 := countBad_or_le C_tot id badRo badFs
    unfold countBadFin at hSub ⊢
    omega
  have hUnionProb :
      QProb.le (badSafetyProb S isCorrupt quorum_k ctx V q_RO q_fs H_kh A)
        (QProb.add
          (QProb.add ⟨countBadFin C_tot badRo, C_tot, hCtotPos⟩
                     ⟨countBadFin C_tot badFs, C_tot, hCtotPos⟩)
          ⟨countBadFin C_tot badForge, C_tot, hCtotPos⟩) := by
    unfold QProb.le QProb.add
    have hDen : (badSafetyProb S isCorrupt quorum_k ctx V q_RO q_fs H_kh A).den = C_tot := rfl
    rw [hDen]
    dsimp only
    calc (badSafetyProb S isCorrupt quorum_k ctx V q_RO q_fs H_kh A).num * (C_tot * C_tot * C_tot)
        ≤ (countBadFin C_tot badRo + countBadFin C_tot badFs + countBadFin C_tot badForge) *
            (C_tot * C_tot * C_tot) := Nat.mul_le_mul_right _ hUnionCount
      _ = ((countBadFin C_tot badRo * C_tot + countBadFin C_tot badFs * C_tot) * C_tot +
            countBadFin C_tot badForge * (C_tot * C_tot)) * C_tot := by
          simp only [Nat.add_mul, Nat.mul_assoc]
  -- 1) Slice out Sign, Kem, Host and Fs to bound `countBadFin C_tot badRo` by `q_RO^2 / 2^256`:
  have hRoProb : QProb.le ⟨countBadFin C_tot badRo, C_tot, hCtotPos⟩ ⟨q_RO * q_RO, R256, r256_pos⟩ := by
    unfold countBadFin countBad
    dsimp only [id_eq]
    rw [qsum_mul_prod K_all ((C_ro * C_fs) * C_kh)]
    have hPerKey : ∀ kTuple : Fin K_all,
        qsum ((C_ro * C_fs) * C_kh) (fun auxCoin =>
          if badRo (finProdJoin kTuple auxCoin) then 1 else 0) * R256 ≤
        (q_RO * q_RO) * ((C_ro * C_fs) * C_kh) := by
      intro kTuple
      let pks := fun j => (S.keygen (tupleGet kTuple j)).1
      let H_sh := StatefulHandler.sum (multiSignsOnceHandler (N_seats := N_seats) S isCorrupt) H_kh
      let st_sign := (multiSignsOnceHandler (N_seats := N_seats) S isCorrupt).init kTuple
      rw [qsum_mul_prod (C_ro * C_fs) C_kh]
      have hSwap :
          qsum (C_ro * C_fs) (fun p1 => qsum C_kh (fun p2 =>
            if badRo (finProdJoin kTuple (finProdJoin p1 p2)) then 1 else 0)) =
          qsum C_kh (fun p2 => qsum C_fs (fun cFs => qsum C_ro (fun cRo =>
            if badRo (finProdJoin kTuple (finProdJoin (finProdJoin cRo cFs) p2)) then 1 else 0))) := by
        have hSw2 : ∀ (A' B' : Nat) (g : Fin A' → Fin B' → Nat),
            qsum A' (fun a => qsum B' (fun b => g a b)) =
            qsum B' (fun b => qsum A' (fun a => g a b)) := by
          intro A' B'
          induction B' with
          | zero => intro _; simp [qsum_const]
          | succ B'' ihB =>
            intro g; simp only [qsum]; rw [qsum_add, ihB (fun a b => g a b.castSucc)]
        rw [hSw2 (C_ro * C_fs) C_kh]
        apply qsum_congr; intro p2
        rw [qsum_mul_prod C_ro C_fs, hSw2 C_ro C_fs]
      rw [hSwap]
      have hPerSlice : ∀ (p2 : Fin C_kh) (cFs : Fin C_fs),
          qsum C_ro (fun cRo =>
            if badRo (finProdJoin kTuple (finProdJoin (finProdJoin cRo cFs) p2)) then 1 else 0) * R256 ≤
          (q_RO * q_RO) * C_ro := by
        intro p2 cFs
        let c1 := sliceRight H_sh (st_sign, H_kh.init p2) (A pks)
        let c0 := sliceRight (lazyRoHandler V.rPos q_fs) ((lazyRoHandler V.rPos q_fs).init cFs) c1
        have hw1 := withinBudget_sliceRight H_sh (hw pks) (st_sign, H_kh.init p2)
        have hw0 := withinBudget_sliceRight (lazyRoHandler V.rPos q_fs) hw1 ((lazyRoHandler V.rPos q_fs).init cFs)
        have hBound0 := lazyRo_broken_count_le_sq r256_pos q_RO c0 hw0 hBudgetRo
        have hEqSlice : ∀ cRo : Fin C_ro,
            badRo (finProdJoin kTuple (finProdJoin (finProdJoin cRo cFs) p2)) =
            (let tab := (lazyRoRun r256_pos q_RO c0 [] cRo).1; roZeroHit tab || roCollision tab) := by
          intro cRo
          dsimp only [badRo, runFullSafetyGame, StatefulHandler.sum, lazyRoHandler, C_ro, C_fs, C_kh]
          simp only [finProdSplit_join]
          have hS1 := runFrom_sum_eq_sliceRight
            (StatefulHandler.sum (lazyRoHandler r256_pos q_RO) (lazyRoHandler V.rPos q_fs))
            H_sh (A pks)
            (((lazyRoHandler r256_pos q_RO).init cRo, (lazyRoHandler V.rPos q_fs).init cFs))
            (st_sign, H_kh.init p2)
          have hS0 := runFrom_sum_eq_sliceRight
            (lazyRoHandler r256_pos q_RO) (lazyRoHandler V.rPos q_fs) c1
            ((lazyRoHandler r256_pos q_RO).init cRo)
            ((lazyRoHandler V.rPos q_fs).init cFs)
          have hL0 := lazyRoHandler_runFrom_eq r256_pos q_RO q_RO c0 [] cRo
          dsimp only [c1, c0, H_sh, pks, st_sign, StatefulHandler.sum, lazyRoHandler] at hS1 hS0 hL0
          rw [hS1, hS0]
          have hTab : ((lazyRoHandler r256_pos q_RO).runFrom ⟨q_RO, [], cRo⟩ c0).1.tab =
              (lazyRoRun r256_pos q_RO c0 [] cRo).1 := congrArg Prod.fst hL0
          exact congrArg (fun t => roZeroHit t || roCollision t) hTab
        have hCongr : qsum C_ro (fun cRo =>
            if badRo (finProdJoin kTuple (finProdJoin (finProdJoin cRo cFs) p2)) then 1 else 0) =
            countBadFin C_ro (fun cRo =>
              let tab := (lazyRoRun r256_pos q_RO c0 [] cRo).1; roZeroHit tab || roCollision tab) := by
          unfold countBadFin countBad
          apply qsum_congr; intro cRo; rw [hEqSlice cRo]; rfl
        rw [hCongr]
        exact hBound0
      have hSumFs : ∀ p2 : Fin C_kh,
          qsum C_fs (fun cFs => qsum C_ro (fun cRo =>
            if badRo (finProdJoin kTuple (finProdJoin (finProdJoin cRo cFs) p2)) then 1 else 0)) * R256 ≤
          (q_RO * q_RO) * (C_ro * C_fs) := by
        intro p2
        rw [qsum_mul_right C_fs R256]
        refine Nat.le_trans (qsum_le_qsum (hPerSlice p2)) ?_
        rw [qsum_const]
        apply Nat.le_of_eq; ac_rfl
      rw [qsum_mul_right C_kh R256]
      refine Nat.le_trans (qsum_le_qsum hSumFs) ?_
      rw [qsum_const]
      apply Nat.le_of_eq; ac_rfl
    exact qprob_le_of_count_mul hCtotPos r256_pos hPerKey
  -- 2) Slice out Sign, Kem, Host and Hash_RO to bound `countBadFin C_tot badFs` by `q_fs * d_rbr / R_fs`:
  have hFsProb : QProb.le ⟨countBadFin C_tot badFs, C_tot, hCtotPos⟩ (QProbAux.scaleNat q_fs eps_rbr) := by
    dsimp only [QProbAux.scaleNat, eps_rbr]
    unfold countBadFin countBad
    dsimp only [id_eq]
    rw [qsum_mul_prod K_all ((C_ro * C_fs) * C_kh)]
    have hPerKey : ∀ kTuple : Fin K_all,
        qsum ((C_ro * C_fs) * C_kh) (fun auxCoin =>
          if badFs (finProdJoin kTuple auxCoin) then 1 else 0) * R_fs ≤
        (q_fs * V.d_rbr) * ((C_ro * C_fs) * C_kh) := by
      intro kTuple
      let pks := fun j => (S.keygen (tupleGet kTuple j)).1
      let H_sh := StatefulHandler.sum (multiSignsOnceHandler (N_seats := N_seats) S isCorrupt) H_kh
      let st_sign := (multiSignsOnceHandler (N_seats := N_seats) S isCorrupt).init kTuple
      rw [qsum_mul_prod (C_ro * C_fs) C_kh]
      have hSw2 : ∀ (A' B' : Nat) (g : Fin A' → Fin B' → Nat),
          qsum A' (fun a => qsum B' (fun b => g a b)) =
          qsum B' (fun b => qsum A' (fun a => g a b)) := by
        intro A' B'
        induction B' with
        | zero => intro _; simp [qsum_const]
        | succ B'' ihB =>
          intro g; simp only [qsum]; rw [qsum_add, ihB (fun a b => g a b.castSucc)]
      rw [hSw2 (C_ro * C_fs) C_kh]
      have hPerKh : ∀ p2 : Fin C_kh,
          qsum (C_ro * C_fs) (fun p1 =>
            if badFs (finProdJoin kTuple (finProdJoin p1 p2)) then 1 else 0) * R_fs ≤
          (q_fs * V.d_rbr) * (C_ro * C_fs) := by
        intro p2
        rw [qsum_mul_prod C_ro C_fs]
        have hPerRo : ∀ cRo : Fin C_ro,
            qsum C_fs (fun cFs =>
              if badFs (finProdJoin kTuple (finProdJoin (finProdJoin cRo cFs) p2)) then 1 else 0) * R_fs ≤
            (q_fs * V.d_rbr) * C_fs := by
          intro cRo
          let c1 := sliceRight H_sh (st_sign, H_kh.init p2) (A pks)
          let c0 := sliceLeft (lazyRoHandler r256_pos q_RO) ((lazyRoHandler r256_pos q_RO).init cRo) c1
          have hw1 := withinBudget_sliceRight H_sh (hw pks) (st_sign, H_kh.init p2)
          have hw0 := withinBudget_sliceLeft (lazyRoHandler r256_pos q_RO) hw1 ((lazyRoHandler r256_pos q_RO).init cRo)
          have hBound0 := lazyRo_rbr_fs_count_le V.rPos V.rbrBad V.d_rbr q_fs V.degBound c0 hw0 hBudgetFs
          have hEqSlice : ∀ cFs : Fin C_fs,
              badFs (finProdJoin kTuple (finProdJoin (finProdJoin cRo cFs) p2)) =
              roRbrHit V.rbrBad (lazyRoRun V.rPos q_fs c0 [] cFs).1 := by
            intro cFs
            dsimp only [badFs, runFullSafetyGame, StatefulHandler.sum, lazyRoHandler, C_ro, C_fs, C_kh]
            simp only [finProdSplit_join]
            have hS1 := runFrom_sum_eq_sliceRight
              (StatefulHandler.sum (lazyRoHandler r256_pos q_RO) (lazyRoHandler V.rPos q_fs))
              H_sh (A pks)
              (((lazyRoHandler r256_pos q_RO).init cRo, (lazyRoHandler V.rPos q_fs).init cFs))
              (st_sign, H_kh.init p2)
            have hS0 := runFrom_sum_eq_sliceLeft
              (lazyRoHandler r256_pos q_RO) (lazyRoHandler V.rPos q_fs) c1
              ((lazyRoHandler r256_pos q_RO).init cRo)
              ((lazyRoHandler V.rPos q_fs).init cFs)
            have hL0 := lazyRoHandler_runFrom_eq V.rPos q_fs q_fs c0 [] cFs
            dsimp only [c1, c0, H_sh, pks, st_sign, StatefulHandler.sum, lazyRoHandler] at hS1 hS0 hL0
            rw [hS1, hS0]
            have hTab : ((lazyRoHandler V.rPos q_fs).runFrom ⟨q_fs, [], cFs⟩ c0).1.tab =
                (lazyRoRun V.rPos q_fs c0 [] cFs).1 := congrArg Prod.fst hL0
            exact congrArg (roRbrHit V.rbrBad) hTab
          have hCongr : qsum C_fs (fun cFs =>
              if badFs (finProdJoin kTuple (finProdJoin (finProdJoin cRo cFs) p2)) then 1 else 0) =
              countBadFin C_fs (fun cFs => roRbrHit V.rbrBad (lazyRoRun V.rPos q_fs c0 [] cFs).1) := by
            unfold countBadFin countBad
            apply qsum_congr; intro cFs; rw [hEqSlice cFs]; rfl
          rw [hCongr]
          exact hBound0
        rw [qsum_mul_right C_ro R_fs]
        refine Nat.le_trans (qsum_le_qsum hPerRo) ?_
        rw [qsum_const]
        apply Nat.le_of_eq; ac_rfl
      rw [qsum_mul_right C_kh R_fs]
      refine Nat.le_trans (qsum_le_qsum hPerKh) ?_
      rw [qsum_const]
      apply Nat.le_of_eq; ac_rfl
    exact qprob_le_of_count_mul hCtotPos V.rPos hPerKey
  -- 3) Apply `eufCmaReduction_advantage_bound` to `badForge`:
  have hForgeProb :
      QProb.le ⟨countBadFin C_tot badForge, C_tot, hCtotPos⟩
        (QProbAux.scaleNat N_seats (reducedSingleEufCmaForgeProb hN S (seatPlace isCorrupt) H_aux B_sign)) :=
    eufCmaReduction_advantage_bound hN S (seatPlace isCorrupt) H_aux B_sign
  exact QProb.le_trans hUnionProb (QProb.add_le_add (QProb.add_le_add hRoProb hFsProb) hForgeProb)

/-! ## 3. Theorem 2 — `censorship_and_exit` -/

/-- Completely halted off-chain committee signing handler: `100%` of committee seats refuse to sign
off-chain batch anchors (`none` on every signing query). -/
def haltedSignHandler (N_seats : Nat) (Msg Sig : Type) :
    StatefulHandler (multiSignSpec N_seats Msg Sig) Unit where
  coins    := 1
  coinsPos := Nat.zero_lt_one
  init     := fun _ => ()
  handle   := fun _ () _ => ((), none)

/-- Completely halted threshold share-release handler: `100%` of committee seats withhold decryption
shares (`none` on every share, open, decap, and challenge query). -/
def haltedKemHandler (M_slots SCoins : Nat) (DK CT Key : Type) :
    StatefulHandler (multiKemSpec M_slots SCoins DK CT Key) Unit where
  coins    := 1
  coinsPos := Nat.zero_lt_one
  init     := fun _ => ()
  handle   := fun _ () ask =>
    match ask with
    | .share _     => ((), .shareAns none)
    | .openSlot _  => ((), .openSlotAns none)
    | .decap _ _   => ((), .decapAns none)
    | .challenge _ => ((), .challengeAns none)

-- A direct L1 sender seals to the ticket of its clock window (`slot >> K`), independent of its
-- assigned inbox sequence `seq`: every checked quorum opens the sealed entry to the same plaintext
-- regardless of `seq`, and any copy under another entry header or clock window is deterministically void.
open PanZk.Zkvm.ClockWindowEnvelope in
theorem direct_l1_envelope_position_free
    {WKey Col Tape Head Share Sealed : Type} [DecidableEq Head]
    (R : Reading WKey Col Tape Head Share) (B : Body Tape Bound Sealed)
    (cols : Nat → Col) (vault : Bytes) (epoch K : Nat)
    (e e' : Entry) (T : Tape) (h : Head) (m : Bytes) (keys : List (Nat × WKey))
    (made : R.make cols T = some h) (c : Checked R cols keys)
    (sameWindow : windowOf K e'.postedSlot = windowOf K e.postedSlot)
    (sameHeader : e'.header = e.header) :
    verdict R B cols (boundOf vault epoch K e') h (B.close T (boundOf vault epoch K e) m) keys =
      Verdict.valid m := by
  have hBound : boundOf vault epoch K e' = boundOf vault epoch K e := by
    unfold boundOf
    rw [sameWindow, sameHeader]
  rw [hBound]
  exact sealed_is_read R B cols (boundOf vault epoch K e) T h m keys made c

open PanZk.Zkvm.ClockWindowEnvelope in
theorem direct_l1_window_envelope_copied_void
    {WKey Col Tape Head Share Sealed : Type} [DecidableEq Head]
    (R : Reading WKey Col Tape Head Share) (B : Body Tape Bound Sealed)
    (cols : Nat → Col) (vault : Bytes) (epoch K : Nat)
    (e e' : Entry) (T : Tape) (h : Head) (m : Bytes) (keys : List (Nat × WKey))
    (made : R.make cols T = some h) (c : Checked R cols keys)
    (other : e'.header ≠ e.header ∨ windowOf K e'.postedSlot ≠ windowOf K e.postedSlot) :
    verdict R B cols (boundOf vault epoch K e') h (B.close T (boundOf vault epoch K e) m) keys =
      Verdict.void :=
  copied_entry_void R B cols vault epoch K e e' T h m keys made c other

/-- Unified settled-state holder witness covering every SolanaSquared custody class:
untaken direct L1 log deposits, native/token/`Takes` accounts, `VkAccount`s that leave by a proof under their key, Option B
`PqQuorumWallet` active-quorum and lost-device guardian-recovered smart wallets, and settled
shielded `DRGPOOL5` notes. -/
inductive SettledHolderWitness {M : Type} (H : Comp) (Q : Asked)
    (N : PanZk.Zkvm.SolanaSquared.Book.Native M)
    (C : PanZk.Bushel.GuardedWallet.Checks) (X vault : Dg) (v : Vault) (s : L2State)
    (to : Dg) (n : Nat) : Type where
  /-- Untaken direct L1 forced-inclusion log entry / deposit (`v.inbox ≤ i`). -/
  | untakenL1Deposit (i : Nat)
      (hPos : 0 < n)
      (hUntaken : v.inbox ≤ i)
      (hDep : v.deposits[i]? = some (to, n))
      (hFresh : i ∉ v.reclaimed)
  /-- Native Solana / token / one-time / signer / unmade-`homeAt` account via `Takes`. -/
  | nativeOrTokenTakes (k : Key) (acc : Account) (p : Option (PanZk.Zkvm.SolanaSquared.Book.Seen M))
      (hHere : (k, acc) ∈ s.accounts)
      (hTakes : Takes H Q N vault (enc k acc) (out v.escaped (slot k)) p to n)
      (hPos : 0 < n)
      (hFits : out v.escaped (slot k) + n ≤ lam acc)
  /-- `VkAccount` leaving by a proof under its key (`Moves.leave`). Where the key has a floor, the
  leg that proof is of is one the floor allows (`proved_exit_keeps_the_floor`). -/
  | vkAccountByProof (k : Key) (w : VkAccount) (com : Dg) (d0 : Word)
      (hHere : (k, .vk w) ∈ s.accounts)
      (hUnshown : ∀ e ∈ v.shown, e.1 ≠ slot k)
      (hSlotFits : s.slot + (v.lease + v.wind + 1) < 2 ^ 64)
      (hPos : 0 < n)
      (hMoves : d0.toInt = -(n : Int))
      (hProves : N.proves (nar w.vk)
        (exitLeg H vault (nar k) (nar w.vk) to (stand v.went (slot k) (nar w.commitment)) com d0
          (w64 w.nonce + w64 (legs v.went (slot k)))
          (w64 (s.slot + (v.lease + v.wind + 1)))) = true)
      (hFits : out v.escaped (slot k) + n ≤ lam (.vk w))
  /-- Option B `PqQuorumWallet` device-quorum smart wallet (`0` L1 program changes). -/
  | optionBDeviceQuorum (k : Key) (w : VkAccount) (d0 : Word)
      (P : PanZk.Bushel.GuardedWallet.Policy) (ws : PanZk.Bushel.GuardedWallet.State)
      (ap : PanZk.Bushel.PqSmartWallet.Approval)
      (hMade : PanZk.Bushel.PqQuorumWallet.BookMade H Q C N X)
      (hHere : (k, .vk w) ∈ s.accounts)
      (hUnder : nar w.vk = X)
      (hUnshown : ∀ e ∈ v.shown, e.1 ≠ slot k)
      (hStands : PanZk.Bushel.PqQuorumWallet.Stands H Q P ws (stand v.went (slot k) (nar w.commitment)))
      (hLive : ws.frozen = false)
      (hSlotFits : s.slot + (v.lease + v.wind + 1) < 2 ^ 64)
      (hPos : 0 < n)
      (hMoves : d0.toInt = -(n : Int))
      (hOutIn : PanZk.Bushel.PqQuorumWallet.OutIn H Q vault k X to
        (PanZk.Bushel.PqQuorumWallet.commit H P ws) (PanZk.Bushel.PqQuorumWallet.commit H P ws)
        d0 w (legs v.went (slot k)) (w64 (s.slot + (v.lease + v.wind + 1))))
      (hQuorum : PanZk.Bushel.PqSmartWallet.quorum C.sv ws.keyset
        (PanZk.Bushel.PqQuorumWallet.signedBytes
          (PanZk.Bushel.PqQuorumWallet.outLeg H vault k X to
            (PanZk.Bushel.PqQuorumWallet.commit H P ws) (PanZk.Bushel.PqQuorumWallet.commit H P ws)
            d0 w (legs v.went (slot k)) (w64 (s.slot + (v.lease + v.wind + 1)))))
        ws.keyset.k ap = true)
      (hFits : out v.escaped (slot k) + n ≤ lam (.vk w))
  /-- Option B `PqQuorumWallet` guardian-recovered smart wallet (original devices lost!). -/
  | optionBGuardianRecovered (k : Key) (w : VkAccount) (to₀ : Dg) (d0 : Word)
      (P : PanZk.Bushel.GuardedWallet.Policy) (ws : PanZk.Bushel.GuardedWallet.State)
      (reqIdx : Nat) (req : PanZk.Bushel.PqSmartWallet.Request)
      (rels : List (Nat × PanZk.Bushel.PqSmartWallet.Release))
      (ap : PanZk.Bushel.PqSmartWallet.Approval)
      (hMade : PanZk.Bushel.PqQuorumWallet.BookMade H Q C N X)
      (hHere : (k, .vk w) ∈ s.accounts)
      (hUnder : nar w.vk = X)
      (hUnshown : ∀ e ∈ v.shown, e.1 ≠ slot k)
      (hStands : PanZk.Bushel.PqQuorumWallet.Stands H Q P ws (stand v.went (slot k) (nar w.commitment)))
      (hLive : ws.frozen = false)
      (hReq : PanZk.Bushel.PqSmartWallet.standing ws.slots reqIdx = some req)
      (hAfter : PanZk.Bushel.PqQuorumWallet.Stands H Q P (PanZk.Bushel.PqQuorumWallet.finished ws req)
        (PanZk.Bushel.PqQuorumWallet.commit H P (PanZk.Bushel.PqQuorumWallet.finished ws req)))
      (hSlotFits : s.slot + (v.lease + v.wind + 1) < 2 ^ 64)
      (hDelay : req.postedAt + P.delay ≤ s.slot + (v.lease + v.wind + 1))
      (hRel : PanZk.Bushel.PqSmartWallet.Formula.eval
        (PanZk.Bushel.GuardedWallet.releasedAt C P req.lane rels)
        ((s.slot + (v.lease + v.wind + 1)) - req.postedAt) P.recovery = true)
      (hOutIn₀ : PanZk.Bushel.PqQuorumWallet.OutIn H Q vault k X to₀
        (PanZk.Bushel.PqQuorumWallet.commit H P ws)
        (PanZk.Bushel.PqQuorumWallet.commit H P (PanZk.Bushel.PqQuorumWallet.finished ws req))
        0#64 w (legs v.went (slot k)) (w64 (s.slot + (v.lease + v.wind + 1))))
      (hPos : 0 < n)
      (hMoves : d0.toInt = -(n : Int))
      (hOutIn₁ : PanZk.Bushel.PqQuorumWallet.OutIn H Q vault k X to
        (PanZk.Bushel.PqQuorumWallet.commit H P (PanZk.Bushel.PqQuorumWallet.finished ws req))
        (PanZk.Bushel.PqQuorumWallet.commit H P (PanZk.Bushel.PqQuorumWallet.finished ws req))
        d0 w (legs v.went (slot k) + 1) (w64 (s.slot + (v.lease + v.wind + 1))))
      (hQuorum : PanZk.Bushel.PqSmartWallet.quorum C.sv req.newKeyset
        (PanZk.Bushel.PqQuorumWallet.signedBytes
          (PanZk.Bushel.PqQuorumWallet.outLeg H vault k X to
            (PanZk.Bushel.PqQuorumWallet.commit H P (PanZk.Bushel.PqQuorumWallet.finished ws req))
            (PanZk.Bushel.PqQuorumWallet.commit H P (PanZk.Bushel.PqQuorumWallet.finished ws req))
            d0 w (legs v.went (slot k) + 1) (w64 (s.slot + (v.lease + v.wind + 1)))))
        req.newKeyset.k ap = true)
      (hFits : out v.escaped (slot k) + n ≤ lam (.vk w))
  /-- Settled shielded note spend exit (`NotesOut` / `Moves.note`). -/
  | shieldedNoteSpend (k : Key) (w : VkAccount) (nf₀ nf₁ : Dg)
      (hHere : (k, .vk w) ∈ s.accounts)
      (hShown : N.proves (nar w.vk)
        (noteOut H vault (nar k) to (stand v.went (slot k) (nar w.commitment)) nf₀ nf₁ n) = true)
      (hNew : (slot k, nf₀) ∉ v.shown ∧ (slot k, nf₁) ∉ v.shown)
      (hTwo : nf₀ ≠ nf₁)
      (hPos : 0 < n)
      (hFits : out v.escaped (slot k) + n ≤ lam (.vk w))

/-- Bounded-window L1 exit outcome: within `now = v.settledAt + v.lease + v.wind + 1`, the holder
freezes `v` if still live (with `0` committee signatures) and executes L1 `Moves` paying `[(to, n)]`
(`0 < n`). -/
def HolderExitsWithinWindow {M : Type} (H : Comp) (Q : Asked)
    (N : PanZk.Zkvm.SolanaSquared.Book.Native M) (vault : Dg) (v : Vault) (to : Dg) (n : Nat) : Prop :=
  let now := v.settledAt + v.lease + v.wind + 1
  0 < n ∧
  ∃ vFrozen vOut : Vault,
    vFrozen.frozen = true ∧
    (v.frozen = true ∧ vFrozen = v ∨ Moves H Q N vault now v [] vFrozen) ∧
    (Moves H Q N vault now vFrozen [(to, n)] vOut ∨
     ∃ (to₀ : Dg) (vMid : Vault),
       Moves H Q N vault now vFrozen [(to₀, 0)] vMid ∧
       Moves H Q N vault now vMid [(to, n)] vOut)

/-- **Deterministic Unilateral L1 Exit Lemma (`unilateral_l1_exit_of_not_broken`):**
Whenever `¬ Broken H Q`, every `SettledHolderWitness` on a reachable settled vault `v` (`Reached`,
`Under`) unilaterally achieves `HolderExitsWithinWindow` at `now = v.settledAt + v.lease + v.wind + 1`
with zero off-chain committee, prover, or share-release assistance. -/
theorem unilateral_l1_exit_of_not_broken {M : Type} {H : Comp} {Q : Asked}
    {N : PanZk.Zkvm.SolanaSquared.Book.Native M}
    {C : PanZk.Bushel.GuardedWallet.Checks} {X vault : Dg} {v : Vault} {s : L2State}
    {to : Dg} {n : Nat}
    (nb : ¬ Broken H Q)
    (hReached : Reached H Q N vault v)
    (hUnder : Under H Q v s)
    (wit : SettledHolderWitness H Q N C X vault v s to n) :
    HolderExitsWithinWindow H Q N vault v to n := by
  let now := v.settledAt + v.lease + v.wind + 1
  -- Step 1: obtain frozen vault `vF` at `now` with identical settled root/deposits/exits/went/shown/escaped
  have hFreeze : ∃ vF : Vault,
      vF.frozen = true ∧
      Reached H Q N vault vF ∧
      Under H Q vF s ∧
      (v.frozen = true ∧ vF = v ∨ Moves H Q N vault now v [] vF) ∧
      vF.inbox = v.inbox ∧ vF.deposits = v.deposits ∧ vF.reclaimed = v.reclaimed ∧
      vF.escaped = v.escaped ∧ vF.went = v.went ∧ vF.shown = v.shown ∧ vF.settledAt = v.settledAt := by
    cases hf : v.frozen with
    | true =>
      exact ⟨v, hf, hReached, hUnder, Or.inl ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | false =>
      have hMv : Moves H Q N vault now v [] { v with frozen := true } :=
        (no_permanent_lock_under_dead_committee nb hReached now).1 hf (by omega)
      exact ⟨{ v with frozen := true }, rfl, .then_ now hReached hMv,
        ⟨hUnder.good, hUnder.within, hUnder.asked, hUnder.root, hUnder.backed, hUnder.vault⟩,
        Or.inr hMv, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨vF, hFroz, hReachF, hUnderF, hStep0, hInb, hDepE, hRecE, hEscE, hWentE, hShE, hSetE⟩ := hFreeze
  cases wit with
  | untakenL1Deposit i hPos hUntaken hDep hFresh =>
    obtain ⟨vOut, hMvOut⟩ := ((no_permanent_lock_under_dead_committee nb hReachF now).2 hFroz hUnderF).1
      i to n (hInb ▸ hUntaken) (hDepE ▸ hDep) (hRecE ▸ hFresh)
    exact ⟨hPos, vF, vOut, hFroz, hStep0, Or.inl hMvOut⟩
  | nativeOrTokenTakes k acc p hHere hTakes hPos hFits =>
    obtain ⟨vOut, hMvOut⟩ := ((no_permanent_lock_under_dead_committee nb hReachF now).2 hFroz hUnderF).2.2.1
      (k, acc) hHere p to n (hEscE ▸ hTakes) hPos (hEscE ▸ hFits)
    exact ⟨hPos, vF, vOut, hFroz, hStep0, Or.inl hMvOut⟩
  | vkAccountByProof k w com d0 hHere hUnshown hSlot hPos hMoves hProves hFits =>
    have hWhen : vF.settledAt ≤ now ∧ now ≤ now ∧ now ≤ now + proofAge := by
      rw [hSetE]; dsimp only [now]; omega
    have hAt : (w64 (s.slot + (v.lease + v.wind + 1))).toNat = s.slot + (now - vF.settledAt) := by
      rw [PanZk.Zkvm.SolanaSquared.Book.w64_toNat hSlot, hSetE]
      dsimp only [now]; omega
    obtain ⟨vOut, hMvOut, _⟩ := every_vk_account_can_escape_frozen_vault nb hReachF hFroz hUnderF
      hHere (by rw [hShE]; exact hUnshown) hWhen hAt hMoves
      (by rw [hWentE]; exact hProves) (by rw [hEscE]; exact hFits)
    exact ⟨hPos, vF, vOut, hFroz, hStep0, Or.inl hMvOut⟩
  | optionBDeviceQuorum k w d0 P ws ap hMade hHere hUnd hUnshown hStands hLive hSlot hPos hMoves hOutIn hQuo hFits =>
    have hWhen : vF.settledAt ≤ now ∧ now ≤ now ∧ now ≤ now + proofAge := by
      rw [hSetE]; dsimp only [now]; omega
    have hAt : (w64 (s.slot + (v.lease + v.wind + 1))).toNat = s.slot + (now - vF.settledAt) := by
      rw [PanZk.Zkvm.SolanaSquared.Book.w64_toNat hSlot, hSetE]
      dsimp only [now]; omega
    obtain ⟨_, vOut, hMvOut, _⟩ :=
      PanZk.Bushel.PqQuorumWallet.mldsa_wallet_escapes_frozen_vault_zero_l1_change
        nb hMade hReachF hFroz hUnderF hHere hUnd (by rw [hShE]; exact hUnshown)
        (by rw [hWentE]; exact hStands) hLive hWhen hAt hMoves
        (by rw [hWentE]; exact hOutIn) (by rw [hWentE]; exact hQuo) (by rw [hEscE]; exact hFits)
    exact ⟨hPos, vF, vOut, hFroz, hStep0, Or.inl hMvOut⟩
  | optionBGuardianRecovered k w to₀ d0 P ws reqIdx req rels ap hMade hHere hUnd hUnshown hStands hLive
      hReq hAfter hSlot hDelay hRel hOutIn₀ hPos hMoves hOutIn₁ hQuo hFits =>
    have hWhen : vF.settledAt ≤ now ∧ now ≤ now ∧ now ≤ now + proofAge := by
      rw [hSetE]; dsimp only [now]; omega
    have hAt : (w64 (s.slot + (v.lease + v.wind + 1))).toNat = s.slot + (now - vF.settledAt) := by
      rw [PanZk.Zkvm.SolanaSquared.Book.w64_toNat hSlot, hSetE]
      dsimp only [now]; omega
    have hSlotEq : (w64 (s.slot + (v.lease + v.wind + 1))).toNat = s.slot + (v.lease + v.wind + 1) :=
      PanZk.Zkvm.SolanaSquared.Book.w64_toNat hSlot
    obtain ⟨_, _, v₁, v₂, hMv₁, hMv₂, _⟩ :=
      PanZk.Bushel.PqQuorumWallet.recovered_wallet_escapes_frozen_vault
        nb hMade hReachF hFroz hUnderF hHere hUnd (by rw [hShE]; exact hUnshown)
        (by rw [hWentE]; exact hStands) hLive hReq hAfter hWhen hAt
        (by rw [hSlotEq]; exact hDelay) (by rw [hSlotEq]; exact hRel)
        (by rw [hWentE]; exact hOutIn₀) hWhen hAt hMoves
        (by rw [hWentE]; exact hOutIn₁) (by rw [hWentE]; exact hQuo) (by rw [hEscE]; exact hFits)
    exact ⟨hPos, vF, v₂, hFroz, hStep0, Or.inr ⟨to₀, v₁, hMv₁, hMv₂⟩⟩
  | shieldedNoteSpend k w nf₀ nf₁ hHere hShown hNew hTwo hPos hFits =>
    obtain ⟨vOut, hMvOut, _⟩ := every_note_can_leave_frozen_vault nb hReachF hFroz hUnderF
      hHere (now := now) (by rw [hWentE]; exact hShown) (by rw [hShE]; exact hNew)
      hTwo hPos (by rw [hEscE]; exact hFits)
    exact ⟨hPos, vF, vOut, hFroz, hStep0, Or.inl hMvOut⟩

/-- Run any adversary/environment trace `envComp` over `RO ⊕ₒ HaltedSign ⊕ₒ HaltedKem ⊕ₒ SvmHost`
where `100%` of off-chain committee seats and share-holders are halted. -/
def runHaltedOffChainGame {Q_fs : Type} [DecidableEq Q_fs] {R_fs : Nat} (hR_fs : 0 < R_fs)
    (N_seats : Nat) (Msg Sig : Type) (M_slots SCoins : Nat) (DK CT Key : Type)
    {HostAsk HostAns St_host α : Type}
    (q_RO q_fs : Nat)
    (H_host : StatefulHandler (svmHostSpec HostAsk HostAns) St_host)
    (envComp : OracleComp
      (solanaSquaredOracleSpec Q_fs R_fs N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) α)
    (ω : Fin ((powCoins R256 q_RO * powCoins R_fs q_fs) * (1 * (1 * H_host.coins)))) :
    RoTable (Dg × Dg) R256 × α :=
  let H_ro := StatefulHandler.sum (lazyRoHandler r256_pos q_RO) (lazyRoHandler hR_fs q_fs)
  let H_rest := StatefulHandler.sum (haltedSignHandler N_seats Msg Sig)
    (StatefulHandler.sum (haltedKemHandler M_slots SCoins DK CT Key) H_host)
  let H_full := StatefulHandler.sum H_ro H_rest
  let ((stRo', _), out) := H_full.runFrom (H_full.init ω) envComp
  (stRo'.1.tab, out)

open Classical in
/-- Probability that a holder with a valid settled state witness succeeds (respectively fails) to
exit within the bounded L1 window under `100%` off-chain committee/prover/share halt. -/
noncomputable def censorshipExitProbs {M Q_fs : Type} [DecidableEq Q_fs] {R_fs : Nat}
    (hR_fs : 0 < R_fs) (N_seats : Nat) (Msg Sig : Type) (M_slots SCoins : Nat) (DK CT Key : Type)
    {HostAsk HostAns St_host : Type}
    (N : PanZk.Zkvm.SolanaSquared.Book.Native M)
    (vault : Dg) (to : Dg) (n : Nat)
    (q_RO q_fs : Nat)
    (H_host : StatefulHandler (svmHostSpec HostAsk HostAns) St_host)
    (envComp : OracleComp
      (solanaSquaredOracleSpec Q_fs R_fs N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns)
      (Vault × L2State)) :
    QProb × QProb :=
  let C_tot := (powCoins R256 q_RO * powCoins R_fs q_fs) * (1 * (1 * H_host.coins))
  have hPos : 0 < C_tot :=
    Nat.mul_pos (Nat.mul_pos (powCoins_pos r256_pos q_RO) (powCoins_pos hR_fs q_fs))
      (Nat.mul_pos Nat.zero_lt_one (Nat.mul_pos Nat.zero_lt_one H_host.coinsPos))
  let okPred : Fin C_tot → Bool := fun ω =>
    let (tab_ro, (v, _)) := runHaltedOffChainGame hR_fs N_seats Msg Sig M_slots SCoins DK CT Key
      q_RO q_fs H_host envComp ω
    decide (HolderExitsWithinWindow (compOfRoTable tab_ro) (askedOfRoTable tab_ro) N vault v to n)
  (⟨countBadFin C_tot okPred, C_tot, hPos⟩,
   ⟨countBadFin C_tot (fun ω => !okPred ω), C_tot, hPos⟩)

/-- **Theorem 2 — Unilateral Censorship Resistance & Frozen-Vault Exit (`censorship_and_exit`).**
Even when `100%` of off-chain sequencers, provers, and committee members halt or withhold shares
(`haltedSignHandler`, `haltedKemHandler`), any holder possessing a valid settled state witness
(`SettledHolderWitness`, covering untaken direct L1 deposits, native/token accounts, floored
`VkAccount`s, Option B `PqQuorumWallet` device-quorum and guardian-recovered smart wallets, and
shielded notes) unilaterally exits on L1 within `settledAt + lease + wind + 1` with failure
probability at most `q_RO^2 / 2^256` (`Pr[Exit] + q_RO^2 / 2^256 ≥ 1`). -/
theorem censorship_and_exit {M Q_fs : Type} [DecidableEq Q_fs] {R_fs : Nat}
    (hR_fs : 0 < R_fs) (N_seats : Nat) (Msg Sig : Type) (M_slots SCoins : Nat) (DK CT Key : Type)
    {HostAsk HostAns St_host : Type}
    (N : PanZk.Zkvm.SolanaSquared.Book.Native M)
    (C : PanZk.Bushel.GuardedWallet.Checks) (X vault : Dg) (to : Dg) (n : Nat)
    (q_RO q_fs : Nat)
    (H_host : StatefulHandler (svmHostSpec HostAsk HostAns) St_host)
    (b : Budget (solanaSquaredOracleSpec Q_fs R_fs N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns))
    (hBudgetRo : b.perDom (.inl (.inl ())) ≤ q_RO)
    (envComp : OracleComp
      (solanaSquaredOracleSpec Q_fs R_fs N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns)
      (Vault × L2State))
    (hw : WithinBudget b envComp)
    (hasWitness : ∀ ω,
      let (tab_ro, (v, s)) := runHaltedOffChainGame hR_fs N_seats Msg Sig M_slots SCoins DK CT Key
        q_RO q_fs H_host envComp ω
      Reached (compOfRoTable tab_ro) (askedOfRoTable tab_ro) N vault v ∧
      Under (compOfRoTable tab_ro) (askedOfRoTable tab_ro) v s ∧
      Nonempty (SettledHolderWitness (compOfRoTable tab_ro) (askedOfRoTable tab_ro) N C X vault v s to n)) :
    let probs := censorshipExitProbs hR_fs N_seats Msg Sig M_slots SCoins DK CT Key
      N vault to n q_RO q_fs H_host envComp
    let roBound : QProb := ⟨q_RO * q_RO, R256, r256_pos⟩
    QProb.le probs.2 roBound ∧
    QProb.le QProbAux.one (QProb.add probs.1 roBound) := by
  classical
  intro probs roBound
  let C_ro := powCoins R256 q_RO
  let C_fs := powCoins R_fs q_fs
  let C_rest := 1 * (1 * H_host.coins)
  let C_tot := (C_ro * C_fs) * C_rest
  have hPos : 0 < C_tot :=
    Nat.mul_pos (Nat.mul_pos (powCoins_pos r256_pos q_RO) (powCoins_pos hR_fs q_fs))
      (Nat.mul_pos Nat.zero_lt_one (Nat.mul_pos Nat.zero_lt_one H_host.coinsPos))
  -- Whenever `!okPred ω = true`, `Broken` MUST hold on `tab_ro`, hence `roZeroHit || roCollision`!
  have hFailImpRoBad : ∀ ω : Fin C_tot,
      let (tab_ro, (v, _)) := runHaltedOffChainGame hR_fs N_seats Msg Sig M_slots SCoins DK CT Key
        q_RO q_fs H_host envComp ω
      (!decide (HolderExitsWithinWindow (compOfRoTable tab_ro) (askedOfRoTable tab_ro) N vault v to n)) = true →
      (roZeroHit tab_ro || roCollision tab_ro) = true := by
    intro ω hNotOk
    let res := runHaltedOffChainGame hR_fs N_seats Msg Sig M_slots SCoins DK CT Key q_RO q_fs H_host envComp ω
    obtain ⟨hR, hU, ⟨wit⟩⟩ := hasWitness ω
    by_cases hBr : Broken (compOfRoTable res.1) (askedOfRoTable res.1)
    · exact broken_compOfRoTable_imp_roBad res.1 hBr
    · exfalso
      have hEx := unilateral_l1_exit_of_not_broken hBr hR hU wit
      dsimp only [res] at hEx
      have hn : ∀ {p : Prop} [Decidable p], (!decide p) = true → p → False := by
        intro p inst h hp
        rw [decide_eq_true hp] at h
        cases h
      exact hn hNotOk hEx
  -- Bound `countBadFin C_tot (roZeroHit || roCollision)` by `(q_RO * q_RO) / R256`:
  have hFailBound : probs.2.num * R256 ≤ (q_RO * q_RO) * C_tot := by
    have hSub : probs.2.num ≤ countBadFin C_tot (fun ω =>
        let (tab_ro, _) := runHaltedOffChainGame hR_fs N_seats Msg Sig M_slots SCoins DK CT Key
          q_RO q_fs H_host envComp ω
        roZeroHit tab_ro || roCollision tab_ro) := by
      dsimp only [probs, censorshipExitProbs]
      unfold countBadFin countBad
      dsimp only [id_eq]
      apply qsum_le_qsum; intro ω
      have bound : ∀ x y : Bool, (x = true → y = true) →
          (if x then 1 else 0) ≤ (if y then 1 else 0) := by
        intro x y; cases x <;> cases y <;> decide
      exact bound _ _ (hFailImpRoBad ω)
    refine Nat.le_trans (Nat.mul_le_mul_right R256 hSub) ?_
    unfold countBadFin countBad
    dsimp only [id_eq]
    rw [qsum_mul_prod (C_ro * C_fs) C_rest]
    have hSw : ∀ (A' B' : Nat) (g : Fin A' → Fin B' → Nat),
        qsum A' (fun a => qsum B' (fun b => g a b)) =
        qsum B' (fun b => qsum A' (fun a => g a b)) := by
      intro A' B'
      induction B' with
      | zero => intro _; simp [qsum_const]
      | succ B'' ihB =>
        intro g; simp only [qsum]; rw [qsum_add, ihB (fun a b => g a b.castSucc)]
    rw [hSw (C_ro * C_fs) C_rest]
    let H_rest := StatefulHandler.sum (haltedSignHandler N_seats Msg Sig)
      (StatefulHandler.sum (haltedKemHandler M_slots SCoins DK CT Key) H_host)
    have hPerRest : ∀ pRest : Fin C_rest,
        qsum (C_ro * C_fs) (fun pRo =>
          let (tab_ro, _) := runHaltedOffChainGame hR_fs N_seats Msg Sig M_slots SCoins DK CT Key
            q_RO q_fs H_host envComp (finProdJoin pRo pRest)
          if roZeroHit tab_ro || roCollision tab_ro then 1 else 0) * R256 ≤
        (q_RO * q_RO) * (C_ro * C_fs) := by
      intro pRest
      rw [qsum_mul_prod C_ro C_fs, hSw C_ro C_fs]
      have hPerFs : ∀ cFs : Fin C_fs,
          qsum C_ro (fun cRo =>
            let (tab_ro, _) := runHaltedOffChainGame hR_fs N_seats Msg Sig M_slots SCoins DK CT Key
              q_RO q_fs H_host envComp (finProdJoin (finProdJoin cRo cFs) pRest)
            if roZeroHit tab_ro || roCollision tab_ro then 1 else 0) * R256 ≤
          (q_RO * q_RO) * C_ro := by
        intro cFs
        let c1 := sliceRight H_rest (H_rest.init pRest) envComp
        let c0 := sliceRight (lazyRoHandler hR_fs q_fs) ((lazyRoHandler hR_fs q_fs).init cFs) c1
        have hw1 := withinBudget_sliceRight H_rest hw (H_rest.init pRest)
        have hw0 := withinBudget_sliceRight (lazyRoHandler hR_fs q_fs) hw1 ((lazyRoHandler hR_fs q_fs).init cFs)
        have hB0 := lazyRo_broken_count_le_sq r256_pos q_RO c0 hw0 hBudgetRo
        have hCongr : qsum C_ro (fun cRo =>
            let (tab_ro, _) := runHaltedOffChainGame hR_fs N_seats Msg Sig M_slots SCoins DK CT Key
              q_RO q_fs H_host envComp (finProdJoin (finProdJoin cRo cFs) pRest)
            if roZeroHit tab_ro || roCollision tab_ro then 1 else 0) =
            countBadFin C_ro (fun cRo =>
              let tab := (lazyRoRun r256_pos q_RO c0 [] cRo).1; roZeroHit tab || roCollision tab) := by
          unfold countBadFin countBad
          apply qsum_congr; intro cRo
          dsimp only [id_eq, runHaltedOffChainGame, StatefulHandler.sum, lazyRoHandler,
            haltedSignHandler, haltedKemHandler, C_ro, C_fs, C_rest]
          simp only [finProdSplit_join]
          have hS1 := runFrom_sum_eq_sliceRight
            (StatefulHandler.sum (lazyRoHandler r256_pos q_RO) (lazyRoHandler hR_fs q_fs))
            H_rest envComp
            (((lazyRoHandler r256_pos q_RO).init cRo, (lazyRoHandler hR_fs q_fs).init cFs))
            (H_rest.init pRest)
          have hS0 := runFrom_sum_eq_sliceRight
            (lazyRoHandler r256_pos q_RO) (lazyRoHandler hR_fs q_fs) c1
            ((lazyRoHandler r256_pos q_RO).init cRo) ((lazyRoHandler hR_fs q_fs).init cFs)
          have hL0 := lazyRoHandler_runFrom_eq r256_pos q_RO q_RO c0 [] cRo
          dsimp only [c1, c0, H_rest, StatefulHandler.sum, lazyRoHandler, haltedSignHandler, haltedKemHandler] at hS1 hS0 hL0
          rw [hS1, hS0]
          have hTab : ((lazyRoHandler r256_pos q_RO).runFrom ⟨q_RO, [], cRo⟩ c0).1.tab =
              (lazyRoRun r256_pos q_RO c0 [] cRo).1 := congrArg Prod.fst hL0
          exact congrArg (fun t => if roZeroHit t || roCollision t then 1 else 0) hTab
        rw [hCongr]
        exact hB0
      rw [qsum_mul_right C_fs R256]
      refine Nat.le_trans (qsum_le_qsum hPerFs) ?_
      rw [qsum_const]
      apply Nat.le_of_eq; ac_rfl
    rw [qsum_mul_right C_rest R256]
    refine Nat.le_trans (qsum_le_qsum hPerRest) ?_
    rw [qsum_const]
    dsimp only [C_tot, C_rest, C_ro, C_fs]
    apply Nat.le_of_eq; ac_rfl
  have hLe1 : QProb.le probs.2 roBound := hFailBound
  -- Complement identity: `probs.1.num + probs.2.num = C_tot`, so `1 ≤ probs.1 + roBound`!
  have hComp : probs.1.num + probs.2.num = C_tot := by
    dsimp only [probs, censorshipExitProbs]
    unfold countBadFin countBad
    rw [← qsum_add]
    refine Eq.trans ?_ ((qsum_const C_tot 1).trans (Nat.mul_one _))
    apply qsum_congr
    intro ω
    have hc : ∀ bit : Bool, (if bit then 1 else 0) + (if !bit then 1 else 0) = 1 := by
      intro bit; cases bit <;> rfl
    apply hc
  have hLe2 : QProb.le QProbAux.one (QProb.add probs.1 roBound) := by
    have complement (a b c d t : Nat) (sum : a + b = c) (le : b * R256 ≤ d * c)
        (ht : t = c) : 1 * (t * R256) ≤ (a * R256 + d * t) * 1 := by
      subst t
      rw [Nat.one_mul, Nat.mul_one, ← sum, Nat.add_mul]
      rw [← sum] at le
      exact Nat.add_le_add_left le _
    exact complement probs.1.num probs.2.num C_tot (q_RO * q_RO) probs.1.den hComp hFailBound rfl
  exact ⟨hLe1, hLe2⟩

/-! ## 4. Theorem 3 — `gradual_release_privacy` -/

/-! ### Salted-Leaf Random-Oracle Coupling (`saltedLeaf_hides_value` / `saltSwap`) -/

/-- Whether a queried `(BitVec 64 × Fin SaltCard)` entry in `tab` touches target salt `s`. -/
def roTouchesSalt {SaltCard R : Nat} (s : Fin SaltCard)
    (tab : RoTable (BitVec 64 × Fin SaltCard) R) : Bool :=
  tab.any fun p => p.1.2 == s

private theorem countBad_eqSalt_le_one {SaltCard : Nat} (target : Fin SaltCard) :
    countBadFin SaltCard (fun s : Fin SaltCard => target == s) ≤ 1 := by
  induction SaltCard with
  | zero => exact nomatch target
  | succ m ih =>
    unfold countBadFin countBad
    simp only [id_eq, qsum]
    by_cases hLast : target = Fin.last m
    · subst hLast
      have hZ : qsum m (fun i : Fin m => if (Fin.last m == i.castSucc) = true then 1 else 0) = 0 := by
        rw [← Nat.mul_zero m, ← qsum_const m 0]
        apply qsum_congr; intro i
        have hne : Fin.last m ≠ i.castSucc := fun e => by
          have hv := congrArg Fin.val e; dsimp [Fin.last] at hv; have := i.isLt; omega
        simp [beq_eq_false_iff_ne.mpr hne]
      rw [hZ]; simp
    · have hlt : target.val < m := by
        have := target.isLt
        by_cases h : target.val < m
        · exact h
        · exfalso; apply hLast; exact Fin.ext (by dsimp [Fin.last]; omega)
      let t₀ : Fin m := ⟨target.val, hlt⟩
      have hHead : qsum m (fun i : Fin m => if (target == i.castSucc) = true then 1 else 0) =
          countBadFin m (fun i : Fin m => t₀ == i) := by
        unfold countBadFin countBad
        apply qsum_congr; intro i
        by_cases he : t₀ = i
        · have hv : target = i.castSucc := Fin.ext (by have := congrArg Fin.val he; simpa [t₀] using this)
          simp [he, hv]
        · have hv : target ≠ i.castSucc := fun e => he (Fin.ext (by have := congrArg Fin.val e; simpa [t₀] using this))
          simp [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr hv]
      rw [hHead]
      simp only [beq_eq_false_iff_ne.mpr hLast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih t₀

private theorem countBad_roTouchesSalt_le_length {SaltCard R : Nat} :
    (tab : RoTable (BitVec 64 × Fin SaltCard) R) →
    countBadFin SaltCard (fun s => roTouchesSalt s tab) ≤ tab.length
  | [] => by simp [roTouchesSalt, countBadFin, countBad, qsum_const]
  | (x, y) :: tl => by
    simp only [show ∀ s, roTouchesSalt s ((x, y) :: tl) = ((x.2 == s) || roTouchesSalt s tl) from fun _ => rfl]
    have hOr := countBad_or_le SaltCard id (fun s => x.2 == s) (fun s => roTouchesSalt s tl)
    have h1 := countBad_eqSalt_le_one x.2
    have h2 := countBad_roTouchesSalt_le_length tl
    unfold countBadFin at h1 h2 ⊢
    simp only [List.length_cons]
    omega

private theorem lazyRoRun_tab_length_le {Q α : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R) :
    ∀ (k : Nat) {b : Budget (roSpec Q R)} (c : OracleComp (roSpec Q R) α),
      WithinBudget b c → b.perDom () ≤ k → (tab : RoTable Q R) → (ω : Fin (powCoins R k)) →
      (lazyRoRun hR k c tab ω).1.length ≤ tab.length + k
  | 0, _, .pure _, _, _, tab, _ => by simp [lazyRoRun]
  | 0, _, .query () _ _, .query _ _ _ _ hDom _, hle, _, _ => by omega
  | k + 1, _, .pure _, _, _, tab, _ => by simp [lazyRoRun]
  | k + 1, b, .query () x cont, .query _ _ _ _ _ hCont, hle, tab, ω => by
    have hk : (b.consume ()).perDom () ≤ k := by unfold Budget.consume; simp <;> omega
    simp only [lazyRoRun]
    cases roLookup x tab with
    | some y =>
      dsimp only
      have ih := lazyRoRun_tab_length_le hR k (cont y) (hCont y) hk tab (finProdSplit ω).2
      omega
    | none =>
      dsimp only
      have ih := lazyRoRun_tab_length_le hR k (cont (finProdSplit ω).1)
        (hCont (finProdSplit ω).1) hk ((x, (finProdSplit ω).1) :: tab) (finProdSplit ω).2
      simp only [List.length_cons] at ih
      omega

private theorem roLookup_append_singleton_off {SaltCard R : Nat}
    (x : BitVec 64 × Fin SaltCard) (v₀ : BitVec 64) (sStar : Fin SaltCard) (cLeaf : Fin R)
    (hNe : x.2 ≠ sStar) :
    ∀ (tab : RoTable (BitVec 64 × Fin SaltCard) R),
      roLookup x (tab ++ [((v₀, sStar), cLeaf)]) = roLookup x tab
  | [] => by
    have hx : x ≠ (v₀, sStar) := fun e => hNe (congrArg Prod.snd e)
    simp [roLookup, hx]
  | (k, v) :: tl => by
    unfold roLookup
    by_cases hxk : x = k
    · simp [hxk]
    · simp [hxk, roLookup_append_singleton_off x v₀ sStar cLeaf hNe tl]

private theorem lazyRoRun_seeded_eq_ref_when_untouched {SaltCard R : Nat} {α : Type} (hR : 0 < R)
    (v₀ : BitVec 64) (sStar : Fin SaltCard) (cLeaf : Fin R) :
    ∀ (k : Nat) (c : OracleComp (roSpec (BitVec 64 × Fin SaltCard) R) α)
      (tab : RoTable (BitVec 64 × Fin SaltCard) R) (ω : Fin (powCoins R k)),
      roTouchesSalt sStar (lazyRoRun hR k c tab ω).1 = false →
      (lazyRoRun hR k c (tab ++ [((v₀, sStar), cLeaf)]) ω).2 = (lazyRoRun hR k c tab ω).2 := by
  intro k c
  induction c generalizing k with
  | pure _ => intros; rfl
  | query u x cont ih =>
    cases u
    intro tab ω hNoTouch
    have hEntryTouch : ∀ {t : RoTable (BitVec 64 × Fin SaltCard) R} {y : Fin R},
        (x, y) ∈ t → x.2 = sStar → roTouchesSalt sStar t = true := by
      intro t y hm hs
      unfold roTouchesSalt
      exact List.any_eq_true.mpr ⟨(x, y), hm, by simp [hs]⟩
    have hMonoLookup : ∀ {k' : Nat} {c' : OracleComp (roSpec (BitVec 64 × Fin SaltCard) R) α}
        {t : RoTable (BitVec 64 × Fin SaltCard) R} {ω' : Fin (powCoins R k')} {y : Fin R},
        roLookup x t = some y → (x, y) ∈ (lazyRoRun hR k' c' t ω').1 := by
      intro k' c'
      induction c' generalizing k' with
      | pure _ => intro t _ _ hL; exact roLookup_some_mem hL
      | query u' x' cont' ih' =>
        cases u'
        intro t ω' y hL
        have hPres : ∀ (x₀ : BitVec 64 × Fin SaltCard) (r₀ : Fin R),
            roLookup x₀ t = none → roLookup x ((x₀, r₀) :: t) = some y := by
          intro x₀ r₀ hN
          unfold roLookup
          by_cases he : x = x₀
          · subst he; rw [hL] at hN; nomatch hN
          · simp [he, hL]
        cases k' with
        | zero =>
          simp only [lazyRoRun]
          cases hL' : roLookup x' t with
          | some y' => exact ih' y' hL
          | none    => exact ih' ⟨0, hR⟩ (hPres x' ⟨0, hR⟩ hL')
        | succ k'' =>
          simp only [lazyRoRun]
          cases hL' : roLookup x' t with
          | some y' => exact ih' y' hL
          | none    => exact ih' (finProdSplit ω').1 (hPres x' (finProdSplit ω').1 hL')
    cases k with
    | zero =>
      simp only [lazyRoRun] at hNoTouch ⊢
      cases hL : roLookup x tab with
      | some y =>
        rw [hL] at hNoTouch
        have hNe : x.2 ≠ sStar := fun hs => by
          rw [hEntryTouch (hMonoLookup hL) hs] at hNoTouch; cases hNoTouch
        rw [roLookup_append_singleton_off x v₀ sStar cLeaf hNe tab, hL]
        exact ih y 0 tab ω hNoTouch
      | none =>
        rw [hL] at hNoTouch
        have hIn : (x, ⟨0, hR⟩) ∈ (lazyRoRun hR 0 (cont ⟨0, hR⟩) ((x, ⟨0, hR⟩) :: tab) ω).1 :=
          hMonoLookup (by simp [roLookup])
        have hNe : x.2 ≠ sStar := fun hs => by
          rw [hEntryTouch hIn hs] at hNoTouch; cases hNoTouch
        rw [roLookup_append_singleton_off x v₀ sStar cLeaf hNe tab, hL]
        exact ih ⟨0, hR⟩ 0 ((x, ⟨0, hR⟩) :: tab) ω hNoTouch
    | succ k' =>
      simp only [lazyRoRun] at hNoTouch ⊢
      cases hL : roLookup x tab with
      | some y =>
        rw [hL] at hNoTouch
        have hNe : x.2 ≠ sStar := fun hs => by
          rw [hEntryTouch (hMonoLookup hL) hs] at hNoTouch; cases hNoTouch
        rw [roLookup_append_singleton_off x v₀ sStar cLeaf hNe tab, hL]
        exact ih y k' tab (finProdSplit ω).2 hNoTouch
      | none =>
        rw [hL] at hNoTouch
        have hIn : (x, (finProdSplit ω).1) ∈
            (lazyRoRun hR k' (cont (finProdSplit ω).1) ((x, (finProdSplit ω).1) :: tab) (finProdSplit ω).2).1 :=
          hMonoLookup (by simp [roLookup])
        have hNe : x.2 ≠ sStar := fun hs => by
          rw [hEntryTouch hIn hs] at hNoTouch; cases hNoTouch
        rw [roLookup_append_singleton_off x v₀ sStar cLeaf hNe tab, hL]
        exact ih (finProdSplit ω).1 k' ((x, (finProdSplit ω).1) :: tab) (finProdSplit ω).2 hNoTouch

/-- **Salted-Leaf Adaptive Random-Oracle Hiding Bound (`saltedLeaf_lazyRo_tv_le`):**
Composes `PanZk.Bushel.saltedLeaf_hides_value` (`saltSwap` involution) with `lazyRoRun` to prove
that for any two stores `store₁, store₂ : Nat → BitVec 64` and any `q_RO`-query adaptive distinguisher
observing the public salted leaf digest `HL (store_b 0) sStar` (`sStar : Fin SaltCard` uniform),
the total variation distance between `store₁`'s and `store₂`'s induced output distributions is at
most `q_RO / SaltCard` (and `saltSwap` is an exact involution aligning the two stores' leaf digests). -/
theorem saltedLeaf_lazyRo_tv_le {SaltCard R : Nat} {α : Type} [DecidableEq α]
    (hSalt : 0 < SaltCard) (hR : 0 < R) (q_RO : Nat)
    (store₁ store₂ : Nat → BitVec 64)
    {b : Budget (roSpec (BitVec 64 × Fin SaltCard) R)}
    (D : Fin R → OracleComp (roSpec (BitVec 64 × Fin SaltCard) R) α)
    (hw : ∀ cLeaf, WithinBudget b (D cLeaf))
    (hq : b.perDom () ≤ q_RO) :
    let C_ro := R * powCoins R q_RO
    let C_all := SaltCard * C_ro
    have hPos : 0 < C_all := Nat.mul_pos hSalt (Nat.mul_pos hR (powCoins_pos hR q_RO))
    let dist (store : Nat → BitVec 64) : SampleDist α :=
      ⟨C_all, hPos, fun ω =>
        let (sStar, r1) := finProdSplit ω
        let (cLeaf, roTape) := finProdSplit r1
        (lazyRoRun hR q_RO (D cLeaf) [((store 0, sStar), cLeaf)] roTape).2⟩
    (∀ sStar : Fin SaltCard,
      ∃ π : BitVec 64 × Fin SaltCard → BitVec 64 × Fin SaltCard,
        (∀ x, π (π x) = x) ∧
        (∀ (HL : BitVec 64 → Fin SaltCard → Fin R),
          PanZk.Bushel.leafDigests (fun v s => HL (π (v, s)).1 (π (v, s)).2) store₂ (fun _ => sStar) 0 =
            PanZk.Bushel.leafDigests HL store₁ (fun _ => sStar) 0)) ∧
    QProb.le (SampleDist.tv (dist store₁) (dist store₂)) ⟨q_RO, SaltCard, hSalt⟩ := by
  intro C_ro C_all hPos dist
  refine ⟨fun sStar => ?_, ?_⟩
  · obtain ⟨π, hInv, _, hEq⟩ :=
      PanZk.Bushel.saltedLeaf_hides_value (D := Fin R) 1 store₁ store₂ (fun _ => sStar)
        (fun _ _ hi hj _ => by omega)
    exact ⟨π, hInv, fun HL => hEq HL 0 Nat.zero_lt_one⟩
  · let bad : Fin C_all → Bool := fun ω =>
      let (sStar, r1) := finProdSplit ω
      let (cLeaf, roTape) := finProdSplit r1
      roTouchesSalt sStar (lazyRoRun hR q_RO (D cLeaf) [] roTape).1
    have hAgree : ∀ ω : Fin C_all, bad ω = false → (dist store₁).sample ω = (dist store₂).sample ω := by
      intro ω hGood
      dsimp only [dist, bad] at hGood ⊢
      let sStar := (finProdSplit ω).1
      let cLeaf := (finProdSplit (finProdSplit ω).2).1
      let roTape := (finProdSplit (finProdSplit ω).2).2
      have h1 := lazyRoRun_seeded_eq_ref_when_untouched hR (store₁ 0) sStar cLeaf
        q_RO (D cLeaf) [] roTape hGood
      have h2 := lazyRoRun_seeded_eq_ref_when_untouched hR (store₂ 0) sStar cLeaf
        q_RO (D cLeaf) [] roTape hGood
      simp only [List.nil_append] at h1 h2
      exact h1.trans h2.symm
    have hTvBad := tv_le_of_bad C_all hPos (dist store₁).sample (dist store₂).sample bad hAgree
    refine QProb.le_trans hTvBad ?_
    dsimp only [QProb.le]
    unfold countBadFin countBad
    dsimp only [id_eq]
    rw [qsum_mul_prod SaltCard C_ro]
    have hSw : qsum SaltCard (fun s => qsum C_ro (fun r1 => if bad (finProdJoin s r1) then 1 else 0)) =
        qsum C_ro (fun r1 => qsum SaltCard (fun s => if bad (finProdJoin s r1) then 1 else 0)) := by
      have : ∀ (A' B' : Nat) (g : Fin A' → Fin B' → Nat),
          qsum A' (fun a => qsum B' (fun b => g a b)) =
          qsum B' (fun b => qsum A' (fun a => g a b)) := by
        intro A' B'
        induction B' with
        | zero => intro _; simp [qsum_const]
        | succ B'' ihB =>
          intro g; simp only [qsum]; rw [qsum_add, ihB (fun a b => g a b.castSucc)]
      exact this SaltCard C_ro _
    rw [hSw]
    have hPerRo : ∀ r1 : Fin C_ro,
        qsum SaltCard (fun s => if bad (finProdJoin s r1) then 1 else 0) ≤ q_RO := by
      intro r1
      let cLeaf := (finProdSplit r1).1
      let roTape := (finProdSplit r1).2
      have hLen := lazyRoRun_tab_length_le hR q_RO (D cLeaf) (hw cLeaf) hq [] roTape
      simp only [List.length_nil, Nat.zero_add] at hLen
      have hTouch := countBad_roTouchesSalt_le_length (lazyRoRun hR q_RO (D cLeaf) [] roTape).1
      have hCongr : qsum SaltCard (fun s => if bad (finProdJoin s r1) then 1 else 0) =
          countBadFin SaltCard (fun s => roTouchesSalt s (lazyRoRun hR q_RO (D cLeaf) [] roTape).1) := by
        unfold countBadFin countBad
        apply qsum_congr; intro s
        dsimp only [bad, id_eq, cLeaf, roTape]
        simp only [finProdSplit_join]
      rw [hCongr]
      exact Nat.le_trans hTouch hLen
    have hSum := qsum_le_mul hPerRo
    calc qsum C_ro (fun r1 => qsum SaltCard (fun s => if bad (finProdJoin s r1) then 1 else 0)) * SaltCard
        ≤ (C_ro * q_RO) * SaltCard := Nat.mul_le_mul_right SaltCard hSum
      _ = q_RO * (SaltCard * C_ro) := by
          rw [Nat.mul_comm C_ro q_RO, Nat.mul_assoc, Nat.mul_comm C_ro SaltCard]

/-! ### What Theorem 3 asks of the proof system -/

/-- A proof transcript sampled from the prover's coins, with a pairing of the coins of any two valid
witnesses under which the two transcripts are the same. `gradual_release_privacy` uses nothing else
of the proof system: the transcript in the sealed view is `sample`, and the hop from one witness to
the other is `mapIdx`. A proof system enters Theorem 3 by giving this pairing. -/
structure HidingProofView (W PV : Type) where
  card : Nat
  cardPos : 0 < card
  valid : W → Prop
  sample : W → Fin card → PV
  mapIdx : W → W → Fin card → Fin card
  unmapIdx : W → W → Fin card → Fin card
  unmap_map : ∀ (w₁ w₂ : W) (i : Fin card), unmapIdx w₁ w₂ (mapIdx w₁ w₂ i) = i
  map_unmap : ∀ (w₁ w₂ : W) (j : Fin card), mapIdx w₁ w₂ (unmapIdx w₁ w₂ j) = j
  sample_map : ∀ (w₁ w₂ : W), valid w₁ → valid w₂ → ∀ i : Fin card,
    sample w₂ (mapIdx w₁ w₂ i) = sample w₁ i

/-- The pad machine of `PadCouplingZk`: every committed message is masked by a pad of its own, and
every witness is valid. It is a model of a transcript, with no verifier in it. -/
def padCouplingView {W Ch Tag R : Type} (G : Char2Group R) (prog : List (FsStep W Ch Tag R))
    (hFixed : IsFixedWidthProg prog) (st₀ : FsState Ch Tag R) (S : FinitePadSpace G prog st₀) :
    HidingProofView W (PublicFsOut Ch Tag R) where
  card := S.card
  cardPos := S.cardPos
  valid := fun _ => True
  sample := fun w i => eraseTapeFs (evalProg G prog w (retapeFs (S.toTape i) st₀))
  mapIdx := S.mapIdx
  unmapIdx := S.unmapIdx
  unmap_map := S.unmap_map
  map_unmap := S.map_unmap
  sample_map := fun w₁ w₂ _ _ i => by
    show eraseTapeFs (evalProg G prog w₂ (retapeFs (S.toTape (S.mapIdx w₁ w₂ i)) st₀)) =
      eraseTapeFs (evalProg G prog w₁ (retapeFs (S.toTape i) st₀))
    have hBij := (evalProg_pad_bijection G prog hFixed w₁ w₂ st₀).2.2
      (S.toTape i) (S.provisioned i)
    have hLoc : ∀ (p : List (FsStep W Ch Tag R)) (w : W) (st₁ st₂ : FsState Ch Tag R),
        eraseTapeFs st₁ = eraseTapeFs st₂ →
        (∀ n, st₁.nonce ≤ n → n < st₁.nonce + commitCount p → st₁.padTape n = st₂.padTape n) →
        eraseTapeFs (evalProg G p w st₁) = eraseTapeFs (evalProg G p w st₂) := by
      intro p
      induction p with
      | nil => intro _ _ _ hP _; exact hP
      | cons hd rest ih =>
        intro w st₁ st₂ hP hL
        cases hd with
        | commit tag payload =>
          have hTr := congrArg PublicFsOut.transcript hP
          have hCh := congrArg PublicFsOut.challenges hP
          have hNo := congrArg PublicFsOut.nonce hP
          dsimp only [eraseTapeFs] at hTr hCh hNo
          have hTape : st₁.padTape st₁.nonce = st₂.padTape st₂.nonce := by
            rw [← hNo]; exact hL st₁.nonce (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.succ_pos _))
          refine ih w _ _ (by dsimp [evalStep, eraseTapeFs]; rw [hTape, hTr, hCh, hNo]) (fun n hGe hUp => ?_)
          have hAssoc : (st₁.nonce + 1) + commitCount rest = st₁.nonce + (commitCount rest + 1) := by
            rw [Nat.add_assoc, Nat.add_comm 1]
          exact hL n (Nat.le_of_lt hGe) (hAssoc ▸ hUp)
        | publicMsg tag pubW =>
          have hTr := congrArg PublicFsOut.transcript hP
          have hCh := congrArg PublicFsOut.challenges hP
          have hNo := congrArg PublicFsOut.nonce hP
          dsimp only [eraseTapeFs] at hTr hCh hNo
          exact ih w _ _ (by dsimp [evalStep, eraseTapeFs]; rw [hTr, hCh, hNo]) hL
        | squeeze ro =>
          have hTr := congrArg PublicFsOut.transcript hP
          have hCh := congrArg PublicFsOut.challenges hP
          have hNo := congrArg PublicFsOut.nonce hP
          dsimp only [eraseTapeFs] at hTr hCh hNo
          exact ih w _ _ (by dsimp [evalStep, eraseTapeFs]; rw [hTr, hCh, hNo]) hL
    rw [hLoc prog w₂
      (retapeFs (S.toTape (S.mapIdx w₁ w₂ i)) st₀)
      (retapeFs (padMap G prog w₁ w₂ st₀ (S.toTape i)) st₀)
      rfl (fun n h1 h2 => S.toTape_map_eq w₁ w₂ i n h1 h2)]
    exact hBij

/-! ### Full Pre-Seal Gradual-Release Privacy Reduction (`gradual_release_privacy`) -/

/-- A KEM with a characteristic-2 symmetric key group (`Char2Group Key`) and bijective `randKey`,
enabling exact one-time-pad envelope masking `(ctStar, G.add payload kemKey)`. -/
structure SymmetricKem (KCoins ECoins SCoins : Nat) (EK DK CT Key : Type) extends
    KemScheme KCoins ECoins SCoins EK DK CT Key where
  keyGroup     : Char2Group Key
  randKeyInv   : Key → Fin ECoins
  randKey_left : ∀ c : Fin ECoins, randKeyInv (randKey c) = c
  randKey_right : ∀ k : Key, randKey (randKeyInv k) = k

/-- Public sealed batch view prior to anchor commit / threshold share release:
1. Public KEM keys `eks : Fin M_slots → EK` and sealed envelope `(ct, maskedEnv)` on target `slotIdx`;
2. The proof transcript `zkTranscript`, sampled by a `HidingProofView`;
3. Public salted-leaf commitment digest `leafDigest : Fin R_ro`. -/
structure PublicSealedView (M_slots : Nat) (EK CT Key PV : Type) (R_ro : Nat) where
  eks          : Fin M_slots → EK
  slotIdx      : Fin M_slots
  ctOpt        : Option (CT × Key)
  zkTranscript : PV
  leafDigest   : Fin R_ro

/-- Private witness tuple behind a `PublicSealedView`. -/
structure SecretSealedInputs (Key W : Type) where
  envPayload : Key
  zkWitness  : W
  leafStore  : Nat → BitVec 64

/-- Pre-seal privacy oracle signature for an adversary observing a `PublicSealedView`:
salted-leaf `RO` (`BitVec 64 × Fin SaltCard →ₒ Fin R_ro`) `⊕ₒ` committee `Sign` `⊕ₒ`
threshold `KemRelease` (capped at `< k` shares on `slotIdx` via `decisionRule_exposure_lt_threshold`)
`⊕ₒ` `SvmHost`. -/
abbrev privacyOracleSpec (SaltCard R_ro N_seats : Nat) (Msg Sig : Type)
    (M_slots SCoins : Nat) (DK CT Key HostAsk HostAns : Type) : OracleSpec :=
  roSpec (BitVec 64 × Fin SaltCard) R_ro ⊕ₒ
    multiSignSpec N_seats Msg Sig ⊕ₒ
      multiKemSpec M_slots SCoins DK CT Key ⊕ₒ
        svmHostSpec HostAsk HostAns

/-- Prepend the challenger's single `challenge slotIdx` query and `envPayload` envelope masking
ahead of a `privacyOracleSpec` distinguisher `A`, after slicing `RO`, `Sign`, and `SvmHost` into a
pure `multiKemSpec` computation for `OracleComp.kemReleaseReduction`. -/
def buildKemChallengeComp {SaltCard R_ro N_seats : Nat} {Msg Sig : Type}
    {M_slots SCoins : Nat} {EK DK CT Key PV HostAsk HostAns St_sh : Type}
    (G_key : Char2Group Key) (hR_ro : 0 < R_ro) (q_RO : Nat)
    (H_sh : StatefulHandler (multiSignSpec N_seats Msg Sig ⊕ₒ svmHostSpec HostAsk HostAns) St_sh)
    (eks : Fin M_slots → EK) (slotIdx : Fin M_slots) (envPayload : Key)
    (zkOut : PV)
    (v₀ : BitVec 64) (sStar : Fin SaltCard) (cLeaf : Fin R_ro)
    (roTape : Fin (powCoins R_ro q_RO)) (stSh : St_sh)
    (A : PublicSealedView M_slots EK CT Key PV R_ro →
      OracleComp (privacyOracleSpec SaltCard R_ro N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) Bool) :
    OracleComp (multiKemSpec M_slots SCoins DK CT Key) Bool := do
  let chalResp ← OracleComp.queryOne (spec := multiKemSpec M_slots SCoins DK CT Key) () (.challenge slotIdx)
  let ctOpt : Option (CT × Key) :=
    match chalResp with
    | .challengeAns (some (ct, chalK)) => some (ct, G_key.add envPayload chalK)
    | _ => none
  let view : PublicSealedView M_slots EK CT Key PV R_ro :=
    ⟨eks, slotIdx, ctOpt, zkOut, cLeaf⟩
  -- Interpret RO (seeded with `((v₀, sStar), cLeaf)`), Sign, and SvmHost locally around `A view`:
  let rec loop :
      LazyRoState (BitVec 64 × Fin SaltCard) R_ro → St_sh →
      OracleComp (privacyOracleSpec SaltCard R_ro N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) Bool →
      OracleComp (multiKemSpec M_slots SCoins DK CT Key) Bool
    | _, _, .pure bit => .pure bit
    | stRo, stS, .query (.inl ()) qRo cont =>
      let (stRo', y) := (lazyRoHandler hR_ro q_RO).handle stRo () qRo
      loop stRo' stS (cont y)
    | stRo, stS, .query (.inr (.inl ())) qSign cont =>
      let (stS', y) := H_sh.handle stS (.inl ()) qSign
      loop stRo stS' (cont y)
    | stRo, stS, .query (.inr (.inr (.inl ()))) qKem cont =>
      .query () qKem (fun ans => loop stRo stS (cont ans))
    | stRo, stS, .query (.inr (.inr (.inr ()))) qHost cont =>
      let (stS', y) := H_sh.handle stS (.inr ()) qHost
      loop stRo stS' (cont y)
  loop ⟨q_RO, [((v₀, sStar), cLeaf)], roTape⟩ stSh (A view)

/-- Induced `SampleDist Bool` of `A` in the Real (`useRandKem = false`) or Simulated-Key
(`useRandKem = true`) pre-seal batch privacy experiment over the full product coin space
`(KEM keys × encap/rand/share coins) × (proof coins) × (Salt × cLeaf × RO tape) × (Sign/Host coins)`. -/
def sealedViewDist {KCoins ECoins SCoins M_slots SaltCard R_ro N_seats : Nat}
    {EK DK CT Key W PV Msg Sig HostAsk HostAns St_sh : Type}
    [DecidableEq CT]
    (SKem : SymmetricKem KCoins ECoins SCoins EK DK CT Key) (k_thresh q_kem : Nat)
    (Z : HidingProofView W PV)
    (hSalt : 0 < SaltCard) (hR_ro : 0 < R_ro) (q_RO : Nat)
    (H_sh : StatefulHandler (multiSignSpec N_seats Msg Sig ⊕ₒ svmHostSpec HostAsk HostAns) St_sh)
    (slotIdx : Fin M_slots) (useRandKem : Bool) (sec : SecretSealedInputs Key W)
    (A : PublicSealedView M_slots EK CT Key PV R_ro →
      OracleComp (privacyOracleSpec SaltCard R_ro N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) Bool) :
    SampleDist Bool :=
  let C_kem := powCoins KCoins M_slots * (ECoins * (ECoins * powCoins SCoins q_kem))
  let C_roAll := SaltCard * (R_ro * powCoins R_ro q_RO)
  let C_tail := Z.card * (C_roAll * H_sh.coins)
  have hKemPos : 0 < C_kem :=
    Nat.mul_pos (powCoins_pos SKem.kPos M_slots)
      (Nat.mul_pos SKem.ePos (Nat.mul_pos SKem.ePos (powCoins_pos SKem.sPos q_kem)))
  have hRoPos : 0 < C_roAll :=
    Nat.mul_pos hSalt (Nat.mul_pos hR_ro (powCoins_pos hR_ro q_RO))
  have hTailPos : 0 < C_tail :=
    Nat.mul_pos Z.cardPos (Nat.mul_pos hRoPos H_sh.coinsPos)
  { card := C_kem * C_tail
    cardPos := Nat.mul_pos hKemPos hTailPos
    sample := fun ω =>
      let (wKem, wTail) := finProdSplit ω
      let (kTuple, r1) := finProdSplit wKem
      let (eCoin, r2) := finProdSplit r1
      let (rCoin, sTape) := finProdSplit r2
      let (padIdx, r3) := finProdSplit wTail
      let (roAll, shCoin) := finProdSplit r3
      let (sStar, r4) := finProdSplit roAll
      let (cLeaf, roTape) := finProdSplit r4
      let eks := fun j => (SKem.keygen (tupleGet kTuple j)).1
      let dks := fun j => (SKem.keygen (tupleGet kTuple j)).2
      let zkOut := Z.sample sec.zkWitness padIdx
      let comp := buildKemChallengeComp SKem.keyGroup hR_ro q_RO H_sh eks slotIdx sec.envPayload
        zkOut (sec.leafStore 0) sStar cLeaf roTape (H_sh.init shCoin) A
      runMultiKemGame SKem.toKemScheme k_thresh useRandKem eks dks eCoin rCoin q_kem
        (MultiKemState.init M_slots CT) sTape comp }

/-- Black-box `multiKemSpec` adversary `B_kem` parameterized by deterministic non-KEM coins `wTail`. -/
def privacyKemAdversaryAt {KCoins ECoins SCoins M_slots SaltCard R_ro N_seats : Nat}
    {EK DK CT Key W PV Msg Sig HostAsk HostAns St_sh : Type}
    (SKem : SymmetricKem KCoins ECoins SCoins EK DK CT Key)
    (Z : HidingProofView W PV)
    (hR_ro : 0 < R_ro) (q_RO : Nat)
    (H_sh : StatefulHandler (multiSignSpec N_seats Msg Sig ⊕ₒ svmHostSpec HostAsk HostAns) St_sh)
    (slotIdx : Fin M_slots) (sec : SecretSealedInputs Key W)
    (A : PublicSealedView M_slots EK CT Key PV R_ro →
      OracleComp (privacyOracleSpec SaltCard R_ro N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) Bool)
    (wTail : Fin (Z.card * ((SaltCard * (R_ro * powCoins R_ro q_RO)) * H_sh.coins)))
    (eks : Fin M_slots → EK) :
    OracleComp (multiKemSpec M_slots SCoins DK CT Key) Bool :=
  let (padIdx, r3) := finProdSplit wTail
  let (roAll, shCoin) := finProdSplit r3
  let (sStar, r4) := finProdSplit roAll
  let (cLeaf, roTape) := finProdSplit r4
  let zkOut := Z.sample sec.zkWitness padIdx
  buildKemChallengeComp SKem.keyGroup hR_ro q_RO H_sh eks slotIdx sec.envPayload
    zkOut (sec.leafStore 0) sStar cLeaf roTape (H_sh.init shCoin) A

private theorem sampleDist_tv_bool_le {C : Nat} (hC : 0 < C)
    (s₁ s₂ : Fin C → Bool) {B D : Nat} (hD : 0 < D)
    (hDiff : natAbsDiff (countBadFin C s₁) (countBadFin C s₂) * D ≤ B * C) :
    QProb.le (SampleDist.tv ⟨C, hC, s₁⟩ ⟨C, hC, s₂⟩) ⟨B, D, hD⟩ := by
  let d₁ : SampleDist Bool := ⟨C, hC, s₁⟩
  let d₂ : SampleDist Bool := ⟨C, hC, s₂⟩
  have hCountTrue : ∀ s : Fin C → Bool,
      countIn true (SampleDist.mk C hC s).vals = countBadFin C s := by
    intro s
    unfold SampleDist.vals countBadFin countBad
    dsimp only
    rw [countIn_map_eq_listSumNat, listSumNat_finRange]
    apply qsum_congr; intro i
    simp only [id_eq]
  have hCountFalse : ∀ s : Fin C → Bool,
      countIn false (SampleDist.mk C hC s).vals + countIn true (SampleDist.mk C hC s).vals = C := by
    intro s
    unfold SampleDist.vals
    dsimp only
    rw [countIn_map_eq_listSumNat, countIn_map_eq_listSumNat,
        listSumNat_finRange,
        listSumNat_finRange,
        ← qsum_add]
    refine Eq.trans ?_ ((qsum_const C 1).trans (Nat.mul_one C))
    apply qsum_congr; intro i
    cases s i <;> rfl
  let supp : List Bool := [true, false]
  have hNodup : VecNodup supp := .cons (by simp) (.cons (by simp) .nil)
  have hCov : ∀ (d : SampleDist Bool) (x : Bool), x ∈ d.vals → x ∈ supp := by
    intro _ x _; cases x <;> simp [supp]
  have hTvNum :
      (SampleDist.tv d₁ d₂).num = 2 * natAbsDiff (countBadFin C s₁) (countBadFin C s₂) * C := by
    have hSupp : listSumNat (supp.map fun x =>
        absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card)) =
        (SampleDist.tv d₁ d₂).num := by
      unfold SampleDist.tv
      dsimp only
      apply listSumNat_map_eq_of_support _ supp (dedupList (d₁.vals ++ d₂.vals)) hNodup (nodup_dedupList _)
      intro x hne
      cases x <;> refine ⟨fun _ => (mem_dedupList_iff _ _).mpr ?_, fun _ => by simp [supp]⟩
      · by_cases h1 : false ∈ d₁.vals
        · exact List.mem_append_left _ h1
        · by_cases h2 : false ∈ d₂.vals
          · exact List.mem_append_right _ h2
          · exfalso
            rw [countIn_eq_zero_of_not_mem false h1, countIn_eq_zero_of_not_mem false h2] at hne
            simp [absDiff] at hne
      · by_cases h1 : true ∈ d₁.vals
        · exact List.mem_append_left _ h1
        · by_cases h2 : true ∈ d₂.vals
          · exact List.mem_append_right _ h2
          · exfalso
            rw [countIn_eq_zero_of_not_mem true h1, countIn_eq_zero_of_not_mem true h2] at hne
            simp [absDiff] at hne
    rw [← hSupp]
    dsimp only [supp, List.map, listSumNat, d₁, d₂]
    rw [Nat.add_zero, absDiff_mul_right, absDiff_mul_right]
    have hF1 := hCountFalse s₁
    have hF2 := hCountFalse s₂
    rw [hCountTrue s₁] at hF1 ⊢
    rw [hCountTrue s₂] at hF2 ⊢
    have hAbsEq : absDiff (countIn false (SampleDist.mk C hC s₁).vals)
        (countIn false (SampleDist.mk C hC s₂).vals) =
        natAbsDiff (countBadFin C s₁) (countBadFin C s₂) := by
      unfold absDiff natAbsDiff; omega
    have hAbsT : absDiff (countBadFin C s₁) (countBadFin C s₂) =
        natAbsDiff (countBadFin C s₁) (countBadFin C s₂) := rfl
    rw [hAbsT, hAbsEq, Nat.two_mul, Nat.add_mul]
  unfold QProb.le
  have hDen : (SampleDist.tv d₁ d₂).den = 2 * C * C := rfl
  rw [hTvNum, hDen]
  dsimp only
  calc (2 * natAbsDiff (countBadFin C s₁) (countBadFin C s₂) * C) * D
      = (2 * C) * (natAbsDiff (countBadFin C s₁) (countBadFin C s₂) * D) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ (2 * C) * (B * C) := Nat.mul_le_mul_left (2 * C) hDiff
    _ = B * (2 * C * C) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Extract the pure `roSpec (BitVec 64 × Fin SaltCard) R_ro` slice of `buildKemChallengeComp`
for fixed KEM and Sign/Host coins, proving `WithinBudget` when `A` has RO budget `≤ q_RO`. -/
private def buildRoSliceOfPrivacy {KCoins ECoins SCoins M_slots SaltCard R_ro N_seats : Nat}
    {EK DK CT Key PV Msg Sig HostAsk HostAns St_sh : Type} [DecidableEq CT]
    (SKem : SymmetricKem KCoins ECoins SCoins EK DK CT Key) (k_thresh : Nat) (useRandKem : Bool)
    (H_sh : StatefulHandler (multiSignSpec N_seats Msg Sig ⊕ₒ svmHostSpec HostAsk HostAns) St_sh)
    (eks : Fin M_slots → EK) (dks : Fin M_slots → DK) (eCoin rCoin : Fin ECoins)
    (q_kem : Nat) (sTape : Fin (powCoins SCoins q_kem))
    (slotIdx : Fin M_slots) (envPayload : Key) (zkOut : PV) (stSh : St_sh)
    (A : PublicSealedView M_slots EK CT Key PV R_ro →
      OracleComp (privacyOracleSpec SaltCard R_ro N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) Bool)
    (cLeaf : Fin R_ro) :
    OracleComp (roSpec (BitVec 64 × Fin SaltCard) R_ro) Bool :=
  let (ctStar, realK) := SKem.encap (eks slotIdx) eCoin
  let chalK := if useRandKem then SKem.randKey rCoin else realK
  let stKem₁ : MultiKemState M_slots CT :=
    { MultiKemState.init M_slots CT with challenged := some (slotIdx, ctStar) }
  let view : PublicSealedView M_slots EK CT Key PV R_ro :=
    ⟨eks, slotIdx, some (ctStar, SKem.keyGroup.add envPayload chalK), zkOut, cLeaf⟩
  let rec go (q : Nat) (stK : MultiKemState M_slots CT) (sT : Fin (powCoins SCoins q)) (stS : St_sh) :
      OracleComp (privacyOracleSpec SaltCard R_ro N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) Bool →
      OracleComp (roSpec (BitVec 64 × Fin SaltCard) R_ro) Bool
    | .pure bit => .pure bit
    | .query (.inl ()) qRo cont =>
      .query () qRo (fun y => go q stK sT stS (cont y))
    | .query (.inr (.inl ())) qSign cont =>
      let (stS', y) := H_sh.handle stS (.inl ()) qSign
      go q stK sT stS' (cont y)
    | .query (.inr (.inr (.inr ()))) qHost cont =>
      let (stS', y) := H_sh.handle stS (.inr ()) qHost
      go q stK sT stS' (cont y)
    | .query (.inr (.inr (.inl ()))) ask cont =>
      match ask with
      | .share m =>
        if stK.isShareBlocked k_thresh m then
          go q stK sT stS (cont (.shareAns none))
        else
          let nxt : (q' : Nat) × Fin SCoins × Fin (powCoins SCoins q') :=
            match q, sT with
            | 0, t => ⟨0, ⟨0, SKem.sPos⟩, t⟩
            | q' + 1, t => ⟨q', (finProdSplit t).1, (finProdSplit t).2⟩
          let stK' := { stK with sharesGiven := fun i => if i = m then stK.sharesGiven m + 1 else stK.sharesGiven i }
          go nxt.1 stK' nxt.2.2 stS (cont (.shareAns (some nxt.2.1)))
      | .openSlot m =>
        if stK.isChalSlot m then
          go q stK sT stS (cont (.openSlotAns none))
        else
          let stK' := { stK with slotOpened := fun i => if i = m then true else stK.slotOpened i }
          go q stK' sT stS (cont (.openSlotAns (some (dks m))))
      | .decap m ct =>
        if stK.isForbiddenDecap m ct then
          go q stK sT stS (cont (.decapAns none))
        else
          go q stK sT stS (cont (.decapAns (some (SKem.decap (dks m) ct))))
      | .challenge m =>
        if stK.cannotChallenge k_thresh m then
          go q stK sT stS (cont (.challengeAns none))
        else
          let (ctS, rK) := SKem.encap (eks m) eCoin
          let chK := if useRandKem then SKem.randKey rCoin else rK
          let stK' := { stK with challenged := some (m, ctS) }
          go q stK' sT stS (cont (.challengeAns (some (ctS, chK))))
  go q_kem stKem₁ sTape stSh (A view)

/-- **Theorem 3 — Pre-Seal Gradual-Release Total-Variation Privacy (`gradual_release_privacy`).**
Prior to anchor commit / threshold epoch share release (`0 < k_thresh`, enforced by
`decisionRule_exposure_lt_threshold` so `advShares < k_thresh`), for any two secret batch inputs
`sec₁, sec₂ : SecretSealedInputs Key W` (differing in sealed envelope payload `envPayload`,
multi-round ZK witness `zkWitness`, and salted sparse-tree leaf store `leafStore`) and any budgeted
`OracleComp` adversary `A` over `RO ⊕ₒ Sign ⊕ₒ KemRelease ⊕ₒ SvmHost` making at most `q_RO`
salted-leaf Random Oracle queries:
1. Comparing `sec₁`'s real sealed view against `sec₂`'s random-key simulated view (the proof costs
   nothing, by the pairing of `Z` for the two valid witnesses, + `saltedLeaf_hides_value` /
   `saltSwap`) satisfies:
   $$\mathsf{TV}(\mathcal{D}_{\mathrm{real}}(\mathsf{sec}_1), \mathcal{D}_{\mathrm{sim}}(\mathsf{sec}_2)) \le \mathsf{Adv}_{\mathsf{KemRelease}}(\mathcal{B}_{\mathrm{kem}}) + \frac{q_{\mathrm{RO}}}{|\mathsf{Salt}|}$$
   with $\mathsf{Adv}_{\mathsf{KemRelease}}(\mathcal{B}_{\mathrm{kem}}) = M_{\mathrm{slots}} \cdot \mathsf{Adv}^{\mathrm{IND\text{-}CCA}}_{\mathsf{KEM}}(\mathcal{R}(\mathcal{B}_{\mathrm{kem}}))$
   by `OracleComp.kemReleaseReduction_advantage_eq`;
2. Comparing two **real** sealed views $\mathcal{D}_{\mathrm{real}}(\mathsf{sec}_1)$ and
   $\mathcal{D}_{\mathrm{real}}(\mathsf{sec}_2)$ directly satisfies
   $$\mathsf{TV}(\mathcal{D}_{\mathrm{real}}(\mathsf{sec}_1), \mathcal{D}_{\mathrm{real}}(\mathsf{sec}_2)) \le \mathsf{Adv}_{\mathsf{KemRelease}}(\mathcal{B}_{\mathrm{kem},1}) + \mathsf{Adv}_{\mathsf{KemRelease}}(\mathcal{B}_{\mathrm{kem},2}) + \frac{q_{\mathrm{RO}}}{|\mathsf{Salt}|}$$
   (and when `sec₁.envPayload = sec₂.envPayload`, `0` KEM loss: `TV ≤ q_RO / |Salt|`). -/
theorem gradual_release_privacy
    {KCoins ECoins SCoins M_slots k_thresh SaltCard R_ro N_seats : Nat}
    (hM : 0 < M_slots) (hk : 0 < k_thresh) (hSalt : 0 < SaltCard) (hR_ro : 0 < R_ro)
    {EK DK CT Key W PV Msg Sig HostAsk HostAns St_sh : Type}
    [DecidableEq CT]
    (SKem : SymmetricKem KCoins ECoins SCoins EK DK CT Key) (q_kem q_RO : Nat)
    (Z : HidingProofView W PV)
    (H_sh : StatefulHandler (multiSignSpec N_seats Msg Sig ⊕ₒ svmHostSpec HostAsk HostAns) St_sh)
    (slotIdx : Fin M_slots) (sec₁ sec₂ : SecretSealedInputs Key W)
    (hv₁ : Z.valid sec₁.zkWitness) (hv₂ : Z.valid sec₂.zkWitness)
    (b : Budget (privacyOracleSpec SaltCard R_ro N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns))
    (hBudgetRo : b.perDom (.inl ()) ≤ q_RO)
    (A : PublicSealedView M_slots EK CT Key PV R_ro →
      OracleComp (privacyOracleSpec SaltCard R_ro N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) Bool)
    (hw : ∀ view, WithinBudget b (A view)) :
    let dReal₁ := sealedViewDist SKem k_thresh q_kem Z hSalt hR_ro q_RO H_sh slotIdx false sec₁ A
    let dSim₂  := sealedViewDist SKem k_thresh q_kem Z hSalt hR_ro q_RO H_sh slotIdx true  sec₂ A
    let dReal₂ := sealedViewDist SKem k_thresh q_kem Z hSalt hR_ro q_RO H_sh slotIdx false sec₂ A
    ∃ (wTail₁ wTail₂ : Fin (Z.card * ((SaltCard * (R_ro * powCoins R_ro q_RO)) * H_sh.coins))),
      let B_kem₁ := privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₁ A wTail₁
      let B_kem₂ := privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₂ A wTail₂
      QProb.le (SampleDist.tv dReal₁ dSim₂)
        (QProb.add (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem B_kem₁)
                   ⟨q_RO, SaltCard, hSalt⟩) ∧
      QProb.le (SampleDist.tv dReal₁ dSim₂)
        (QProb.add (QProbAux.scaleNat M_slots (reducedSingleKemCcaAdv hM SKem.toKemScheme k_thresh q_kem B_kem₁))
                   ⟨q_RO, SaltCard, hSalt⟩) ∧
      QProb.le (SampleDist.tv dReal₁ dReal₂)
        (QProb.add
          (QProb.add (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem B_kem₁)
                     (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem B_kem₂))
          ⟨q_RO, SaltCard, hSalt⟩) := by
  intro dReal₁ dSim₂ dReal₂
  let C_kem := powCoins KCoins M_slots * (ECoins * (ECoins * powCoins SCoins q_kem))
  let C_roAll := SaltCard * (R_ro * powCoins R_ro q_RO)
  let C_tail := Z.card * (C_roAll * H_sh.coins)
  have hKemPos : 0 < C_kem :=
    Nat.mul_pos (powCoins_pos SKem.kPos M_slots)
      (Nat.mul_pos SKem.ePos (Nat.mul_pos SKem.ePos (powCoins_pos SKem.sPos q_kem)))
  have hRoPos : 0 < C_roAll :=
    Nat.mul_pos hSalt (Nat.mul_pos hR_ro (powCoins_pos hR_ro q_RO))
  have hTailPos : 0 < C_tail :=
    Nat.mul_pos Z.cardPos (Nat.mul_pos hRoPos H_sh.coinsPos)
  let dSim₁ := sealedViewDist SKem k_thresh q_kem Z hSalt hR_ro q_RO H_sh slotIdx true sec₁ A
  -- Helper: find argmax `wTail : Fin C_tail` maximizing `f wTail` so average ≤ max!
  have hMaxFin : ∀ {L : Nat} (hL : 0 < L) (f : Fin L → Nat),
      ∃ m : Fin L, qsum L f ≤ L * f m := by
    intro L
    induction L with
    | zero => intro hL; omega
    | succ m ih =>
      intro _ f
      cases m with
      | zero =>
        refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
        simp [qsum]
      | succ m' =>
        obtain ⟨best, hBest⟩ := ih (Nat.zero_lt_succ m') (fun i => f i.castSucc)
        by_cases hCmp : f best.castSucc ≤ f (Fin.last (m' + 1))
        · refine ⟨Fin.last (m' + 1), ?_⟩
          rw [qsum_succ]
          have h1 : (m' + 1) * f best.castSucc ≤ (m' + 1) * f (Fin.last (m' + 1)) :=
            Nat.mul_le_mul_left _ hCmp
          rw [Nat.succ_mul]
          omega
        · refine ⟨best.castSucc, ?_⟩
          rw [qsum_succ]
          rw [Nat.succ_mul]
          omega
  -- Hop 1 (`dReal_u` vs `dSim_u` for `sec = sec₁` and `sec = sec₂`): bounded by `multiKemReleaseAdv` at maximizing `wTail`!
  have hKemHop : ∀ sec : SecretSealedInputs Key W,
      ∃ wTail : Fin C_tail,
        let B_kem := privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec A wTail
        QProb.le
          (SampleDist.tv
            (sealedViewDist SKem k_thresh q_kem Z hSalt hR_ro q_RO H_sh slotIdx false sec A)
            (sealedViewDist SKem k_thresh q_kem Z hSalt hR_ro q_RO H_sh slotIdx true  sec A))
          (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem B_kem) := by
    intro sec
    let sliceGap (wTail : Fin C_tail) : Nat :=
      (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem
        (privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec A wTail)).num
    obtain ⟨wStar, hMax⟩ := hMaxFin hTailPos sliceGap
    refine ⟨wStar, ?_⟩
    apply sampleDist_tv_bool_le (Nat.mul_pos hKemPos hTailPos) _ _ hKemPos
    unfold countBadFin countBad
    dsimp only [id_eq]
    rw [qsum_mul_prod C_kem C_tail, qsum_mul_prod C_kem C_tail, qsum_swap C_kem C_tail, qsum_swap C_kem C_tail]
    have hDiffLe :
        natAbsDiff
          (qsum C_tail (fun wT => qsum C_kem (fun wK =>
            if (sealedViewDist SKem k_thresh q_kem Z hSalt hR_ro q_RO H_sh slotIdx false sec A).sample
              (finProdJoin wK wT) then 1 else 0)))
          (qsum C_tail (fun wT => qsum C_kem (fun wK =>
            if (sealedViewDist SKem k_thresh q_kem Z hSalt hR_ro q_RO H_sh slotIdx true sec A).sample
              (finProdJoin wK wT) then 1 else 0))) ≤
        qsum C_tail sliceGap := by
      refine Nat.le_trans (natAbsDiff_qsum_le _ _) ?_
      apply qsum_le_qsum; intro wT
      dsimp only [sliceGap, multiKemReleaseAdv, countBadFin, countBad, id_eq,
        sealedViewDist, privacyKemAdversaryAt]
      simp only [finProdSplit_join]
      exact Nat.le_refl _
    calc natAbsDiff _ _ * C_kem
        ≤ qsum C_tail sliceGap * C_kem := Nat.mul_le_mul_right C_kem hDiffLe
      _ ≤ (C_tail * sliceGap wStar) * C_kem := Nat.mul_le_mul_right C_kem hMax
      _ = sliceGap wStar * (C_kem * C_tail) := by
          rw [Nat.mul_comm C_tail (sliceGap wStar), Nat.mul_assoc, Nat.mul_comm C_tail C_kem]
  obtain ⟨wTail₁, hHop₁⟩ := hKemHop sec₁
  obtain ⟨wTail₂, hHop₂⟩ := hKemHop sec₂
  -- Hop 2 (`dSim₁` -> `dSimMid` switching `envPayload` via `randKey` XOR bijection and `zkWitness` via the pairing of `Z`, at TV = 0):
  let secMid : SecretSealedInputs Key W := ⟨sec₂.envPayload, sec₂.zkWitness, sec₁.leafStore⟩
  let dSimMid := sealedViewDist SKem k_thresh q_kem Z hSalt hR_ro q_RO H_sh slotIdx true secMid A
  have hCannotInit : (MultiKemState.init M_slots CT).cannotChallenge k_thresh slotIdx = false := by
    unfold MultiKemState.cannotChallenge MultiKemState.init
    simp [show ¬ (k_thresh ≤ 0) by omega]
  have hTvZeroMid : (SampleDist.tv dSim₁ dSimMid).num = 0 := by
    -- Bijection on `C_kem * C_tail`: shift `rCoin` by `envPayload₁ ⊕ envPayload₂` via `SKem.keyGroup`,
    -- and permute `padIdx` via `Z.mapIdx sec₁.zkWitness sec₂.zkWitness`, the proof view's coupling.
    let Δenv := SKem.keyGroup.add sec₁.envPayload sec₂.envPayload
    let shiftR (r : Fin ECoins) : Fin ECoins :=
      SKem.randKeyInv (SKem.keyGroup.add (SKem.randKey r) Δenv)
    have hShiftRInvol : ∀ r : Fin ECoins, shiftR (shiftR r) = r := by
      intro r
      dsimp only [shiftR]
      rw [SKem.randKey_right, SKem.keyGroup.add_cancel_right, SKem.randKey_left]
    let permKem (wK : Fin C_kem) : Fin C_kem :=
      let (kT, r1) := finProdSplit wK
      let (eC, r2) := finProdSplit r1
      let (rC, sT) := finProdSplit r2
      finProdJoin kT (finProdJoin eC (finProdJoin (shiftR rC) sT))
    have hPermKemInvol : ∀ wK, permKem (permKem wK) = wK := by
      intro wK
      dsimp only [permKem]
      simp only [finProdSplit_join, hShiftRInvol, finProdJoin_split]
    let mapTail (wT : Fin C_tail) : Fin C_tail :=
      let (padIdx, r3) := finProdSplit wT
      finProdJoin (Z.mapIdx sec₁.zkWitness sec₂.zkWitness padIdx) r3
    let unmapTail (wT : Fin C_tail) : Fin C_tail :=
      let (padIdx, r3) := finProdSplit wT
      finProdJoin (Z.unmapIdx sec₁.zkWitness sec₂.zkWitness padIdx) r3
    let fwd (ω : Fin (C_kem * C_tail)) : Fin (C_kem * C_tail) :=
      let (wK, wT) := finProdSplit ω
      finProdJoin (permKem wK) (mapTail wT)
    let bwd (ω : Fin (C_kem * C_tail)) : Fin (C_kem * C_tail) :=
      let (wK, wT) := finProdSplit ω
      finProdJoin (permKem wK) (unmapTail wT)
    apply sampleDist_tv_zero_of_bijection dSim₁ dSimMid rfl fwd bwd
    · intro ω
      dsimp only [dSim₁, sealedViewDist] at ω
      dsimp only [fwd, bwd, mapTail, unmapTail]
      simp only [finProdSplit_join, hPermKemInvol, Z.unmap_map, finProdJoin_split] <;> rfl
    · intro ω
      dsimp only [dSimMid, sealedViewDist] at ω
      dsimp only [fwd, bwd, mapTail, unmapTail]
      simp only [finProdSplit_join, hPermKemInvol, Z.map_unmap, finProdJoin_split] <;> rfl
    · intro ω
      dsimp only [dSim₁, dSimMid, sealedViewDist, fwd, permKem, mapTail]
      simp only [finProdSplit_join]
      let padIdx := (finProdSplit (finProdSplit ω).2).1
      -- 1) The two transcripts are the same under the pairing:
      have hZkEq :
          Z.sample sec₂.zkWitness (Z.mapIdx sec₁.zkWitness sec₂.zkWitness padIdx) =
          Z.sample sec₁.zkWitness padIdx :=
        Z.sample_map sec₁.zkWitness sec₂.zkWitness hv₁ hv₂ padIdx
      dsimp only [secMid]
      rw [hZkEq]
      -- 2) Masked KEM envelope equality under `shiftR`:
      -- Note that after the initial `.challenge slotIdx` query sets `st.challenged = some (slotIdx, ct*)`,
      -- every subsequent `.challenge` query hits `cannotChallenge = true` and never reads `rCoin` again!
      let rC := (finProdSplit (finProdSplit (finProdSplit (finProdSplit ω).1).2).2).1
      have hKeyEq :
          SKem.keyGroup.add sec₂.envPayload (SKem.randKey (shiftR rC)) =
          SKem.keyGroup.add sec₁.envPayload (SKem.randKey rC) := by
        dsimp only [shiftR, Δenv]
        rw [SKem.randKey_right]
        exact (SKem.keyGroup.xor_shift_elem sec₁.envPayload sec₂.envPayload (SKem.randKey rC)).symm
      dsimp only [buildKemChallengeComp, Bind.bind, Pure.pure, OracleComp.instMonad,
        OracleComp.bind, OracleComp.queryOne, runMultiKemGame]
      rw [hCannotInit]
      dsimp only [rC] at hKeyEq
      simp only [Bool.false_eq_true, ↓reduceIte, hKeyEq]
      -- Once `st.challenged = some _`, `runMultiKemGame` is independent of `rCoin`!
      have hIndepR : ∀ (c : OracleComp (multiKemSpec M_slots SCoins DK CT Key) Bool)
          (q : Nat) (st : MultiKemState M_slots CT) (sT : Fin (powCoins SCoins q))
          (rA rB : Fin ECoins) (eks : Fin M_slots → EK) (dks : Fin M_slots → DK) (eC : Fin ECoins),
          st.challenged.isSome = true →
          runMultiKemGame SKem.toKemScheme k_thresh true eks dks eC rA q st sT c =
          runMultiKemGame SKem.toKemScheme k_thresh true eks dks eC rB q st sT c := by
        intro c
        induction c with
        | pure _ => intros; rfl
        | query u ask cont ih =>
          cases u
          intro q st sT rA rB eks dks eC hSome
          cases ask with
          | share m =>
            dsimp only [runMultiKemGame]
            split <;> exact ih _ _ _ _ rA rB eks dks eC hSome
          | openSlot m =>
            dsimp only [runMultiKemGame]
            split <;> exact ih _ _ _ _ rA rB eks dks eC hSome
          | decap m ct =>
            dsimp only [runMultiKemGame]
            split <;> exact ih _ _ _ _ rA rB eks dks eC hSome
          | challenge m =>
            dsimp only [runMultiKemGame]
            have hCan : st.cannotChallenge k_thresh m = true := by
              unfold MultiKemState.cannotChallenge; rw [hSome]; rfl
            rw [hCan]; simp only [↓reduceIte]
            exact ih _ q st sT rA rB eks dks eC hSome
      refine hIndepR _ _ _ _ (shiftR rC) rC _ _ _ ?_
      rfl
  -- Hop 3 (`dSimMid` -> `dSim₂` switching `sec₁.leafStore` to `sec₂.leafStore` via `saltedLeaf_lazyRo_tv_le`):
  have hSaltHop : QProb.le (SampleDist.tv dSimMid dSim₂) ⟨q_RO, SaltCard, hSalt⟩ := by
    -- Equivalence between `dSim`'s execution on `roAll : Fin C_roAll` and `buildRoSliceOfPrivacy` under `lazyRoRun`!
    let bad : Fin (C_kem * C_tail) → Bool := fun ω =>
      let (wKem, wTail) := finProdSplit ω
      let (kTuple, r1) := finProdSplit wKem
      let (eCoin, r2) := finProdSplit r1
      let (rCoin, sTape) := finProdSplit r2
      let (padIdx, r3) := finProdSplit wTail
      let (roAll, shCoin) := finProdSplit r3
      let (sStar, r4) := finProdSplit roAll
      let (cLeaf, roTape) := finProdSplit r4
      let eks := fun j => (SKem.keygen (tupleGet kTuple j)).1
      let dks := fun j => (SKem.keygen (tupleGet kTuple j)).2
      let zkOut := Z.sample sec₂.zkWitness padIdx
      let sliceComp := buildRoSliceOfPrivacy SKem k_thresh true H_sh eks dks eCoin rCoin q_kem sTape
        slotIdx sec₂.envPayload zkOut (H_sh.init shCoin) A cLeaf
      roTouchesSalt sStar (lazyRoRun hR_ro q_RO sliceComp [] roTape).1
    have hRunEqSlice : ∀ (store : Nat → BitVec 64) (ω : Fin (C_kem * C_tail)),
        let (wKem, wTail) := finProdSplit ω
        let (kTuple, r1) := finProdSplit wKem
        let (eCoin, r2) := finProdSplit r1
        let (rCoin, sTape) := finProdSplit r2
        let (padIdx, r3) := finProdSplit wTail
        let (roAll, shCoin) := finProdSplit r3
        let (sStar, r4) := finProdSplit roAll
        let (cLeaf, roTape) := finProdSplit r4
        let eks := fun j => (SKem.keygen (tupleGet kTuple j)).1
        let dks := fun j => (SKem.keygen (tupleGet kTuple j)).2
        let zkOut := Z.sample sec₂.zkWitness padIdx
        let sliceComp := buildRoSliceOfPrivacy SKem k_thresh true H_sh eks dks eCoin rCoin q_kem sTape
          slotIdx sec₂.envPayload zkOut (H_sh.init shCoin) A cLeaf
        (sealedViewDist SKem k_thresh q_kem Z hSalt hR_ro q_RO H_sh slotIdx true
          ⟨sec₂.envPayload, sec₂.zkWitness, store⟩ A).sample ω =
        (lazyRoRun hR_ro q_RO sliceComp [((store 0, sStar), cLeaf)] roTape).2 := by
      intro store ω
      dsimp only [sealedViewDist, buildKemChallengeComp, buildRoSliceOfPrivacy,
        Bind.bind, Pure.pure, OracleComp.instMonad, OracleComp.bind,
        OracleComp.queryOne, runMultiKemGame]
      rw [hCannotInit]
      simp only [Bool.false_eq_true, ↓reduceIte]
      -- Structural induction equating `runMultiKemGame ... (buildKemChallengeComp.loop ...)` with `lazyRoRun ... (buildRoSliceOfPrivacy.go ...)`!
      let wKem := (finProdSplit ω).1
      let wTail := (finProdSplit ω).2
      let kTuple := (finProdSplit wKem).1
      let eCoin := (finProdSplit (finProdSplit wKem).2).1
      let rCoin := (finProdSplit (finProdSplit (finProdSplit wKem).2).2).1
      let sTape := (finProdSplit (finProdSplit (finProdSplit wKem).2).2).2
      let padIdx := (finProdSplit wTail).1
      let roAll := (finProdSplit (finProdSplit wTail).2).1
      let shCoin := (finProdSplit (finProdSplit wTail).2).2
      let sStar := (finProdSplit roAll).1
      let cLeaf := (finProdSplit (finProdSplit roAll).2).1
      let roTape := (finProdSplit (finProdSplit roAll).2).2
      let eks := fun j => (SKem.keygen (tupleGet kTuple j)).1
      let dks := fun j => (SKem.keygen (tupleGet kTuple j)).2
      let zkOut := Z.sample sec₂.zkWitness padIdx
      let ctStar := (SKem.encap (eks slotIdx) eCoin).1
      let chalK := SKem.randKey rCoin
      let view : PublicSealedView M_slots EK CT Key PV R_ro :=
        ⟨eks, slotIdx, some (ctStar, SKem.keyGroup.add sec₂.envPayload chalK), zkOut, cLeaf⟩
      have hLoopGo : ∀ (c : OracleComp (privacyOracleSpec SaltCard R_ro N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) Bool)
          (remRo : Nat) (tabRo : RoTable (BitVec 64 × Fin SaltCard) R_ro) (tapeRo : Fin (powCoins R_ro remRo))
          (qK : Nat) (stK : MultiKemState M_slots CT) (sTK : Fin (powCoins SCoins qK)) (stS : St_sh),
          runMultiKemGame SKem.toKemScheme k_thresh true eks dks eCoin rCoin qK stK sTK
            (buildKemChallengeComp.loop hR_ro q_RO H_sh ⟨remRo, tabRo, tapeRo⟩ stS c) =
          (lazyRoRun hR_ro remRo
            (buildRoSliceOfPrivacy.go SKem k_thresh true H_sh eks dks eCoin rCoin qK stK sTK stS c)
            tabRo tapeRo).2 := by
        intro c
        induction c with
        | pure _ => intros; rfl
        | query dom ask cont ih =>
          intro remRo tabRo tapeRo qK stK sTK stS
          cases dom with
          | inl u =>
            cases u
            cases remRo with
            | zero =>
              cases hL : roLookup ask tabRo <;>
                simpa only [buildKemChallengeComp.loop, buildRoSliceOfPrivacy.go, lazyRoHandler, lazyRoRun, hL]
                  using ih _ _ _ _ _ _ _ _
            | succ r' =>
              cases hL : roLookup ask tabRo <;>
                simpa only [buildKemChallengeComp.loop, buildRoSliceOfPrivacy.go, lazyRoHandler, lazyRoRun, hL]
                  using ih _ _ _ _ _ _ _ _
          | inr d2 =>
            cases d2 with
            | inl u =>
              cases u
              simp only [buildKemChallengeComp.loop, buildRoSliceOfPrivacy.go]
              exact ih _ remRo tabRo tapeRo qK stK sTK _
            | inr d3 =>
              cases d3 with
              | inr u =>
                cases u
                simp only [buildKemChallengeComp.loop, buildRoSliceOfPrivacy.go]
                exact ih _ remRo tabRo tapeRo qK stK sTK _
              | inl u =>
                cases u
                cases ask <;> simp only [buildKemChallengeComp.loop, buildRoSliceOfPrivacy.go, runMultiKemGame]
                case share m =>
                  cases hB : stK.isShareBlocked k_thresh m
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    cases qK with
                    | zero => exact ih _ remRo tabRo tapeRo 0 _ sTK stS
                    | succ q' => exact ih _ remRo tabRo tapeRo q' _ (finProdSplit sTK).2 stS
                  · simp only [↓reduceIte]
                    exact ih _ remRo tabRo tapeRo qK stK sTK stS
                case openSlot m =>
                  cases hC : stK.isChalSlot m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                    exact ih _ remRo tabRo tapeRo qK _ sTK stS
                case decap m ct =>
                  cases hF : stK.isForbiddenDecap m ct <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                    exact ih _ remRo tabRo tapeRo qK stK sTK stS
                case challenge m =>
                  cases hCan : stK.cannotChallenge k_thresh m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                    exact ih _ remRo tabRo tapeRo qK _ sTK stS
      exact hLoopGo (A view) q_RO [((store 0, sStar), cLeaf)] roTape q_kem
        { MultiKemState.init M_slots CT with challenged := some (slotIdx, ctStar) } sTape (H_sh.init shCoin)
    -- Budget preservation on `buildRoSliceOfPrivacy`:
    have hSliceBudget : ∀ (eks : Fin M_slots → EK) (dks : Fin M_slots → DK) (eCoin rCoin : Fin ECoins)
        (sTape : Fin (powCoins SCoins q_kem)) (zkOut : PV) (stSh : St_sh) (cLeaf : Fin R_ro),
        WithinBudget ⟨fun _ => b.perDom (.inl ()), b.steps⟩
          (buildRoSliceOfPrivacy SKem k_thresh true H_sh eks dks eCoin rCoin q_kem sTape
            slotIdx sec₂.envPayload zkOut stSh A cLeaf) := by
      intro eks dks eCoin rCoin sTape zkOut stSh cLeaf
      dsimp only [buildRoSliceOfPrivacy]
      have hGo : ∀ {b' : Budget (privacyOracleSpec SaltCard R_ro N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns)}
          {c : OracleComp (privacyOracleSpec SaltCard R_ro N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) Bool},
          WithinBudget b' c →
          ∀ (qK : Nat) (stK : MultiKemState M_slots CT) (sTK : Fin (powCoins SCoins qK)) (stS : St_sh),
          WithinBudget ⟨fun _ => b'.perDom (.inl ()), b'.steps⟩
            (buildRoSliceOfPrivacy.go SKem k_thresh true H_sh eks dks eCoin rCoin qK stK sTK stS c) := by
        intro b' c hwb
        induction hwb with
        | pure b' bit => intros; exact .pure _ bit
        | @query b' dom ask cont hSteps hDom _ ih =>
          intro qK stK sTK stS
          cases dom with
          | inl u =>
            cases u
            unfold buildRoSliceOfPrivacy.go
            refine WithinBudget.query (spec := roSpec (BitVec 64 × Fin SaltCard) R_ro)
              (b := ⟨fun _ => b'.perDom (.inl ()), b'.steps⟩) () ask _ hSteps hDom (fun y => ?_)
            refine withinBudget_mono (ih y qK stK sTK stS) ⟨fun _ => ?_, Nat.le_refl _⟩
            unfold Budget.consume; simp
          | inr d2 =>
            cases d2 with
            | inl u =>
              cases u
              unfold buildRoSliceOfPrivacy.go
              refine withinBudget_mono (ih _ qK stK sTK _) ⟨fun _ => ?_, ?_⟩
              · unfold Budget.consume; simp
              · unfold Budget.consume; simp <;> omega
            | inr d3 =>
              cases d3 with
              | inr u =>
                cases u
                unfold buildRoSliceOfPrivacy.go
                refine withinBudget_mono (ih _ qK stK sTK _) ⟨fun _ => ?_, ?_⟩
                · unfold Budget.consume; simp
                · unfold Budget.consume; simp <;> omega
              | inl u =>
                cases u
                have hMono : ∀ {ans} {q' : Nat} {stK' : MultiKemState M_slots CT} {sT' : Fin (powCoins SCoins q')},
                    WithinBudget ⟨fun _ => b'.perDom (.inl ()), b'.steps⟩
                      (buildRoSliceOfPrivacy.go SKem k_thresh true H_sh eks dks eCoin rCoin q' stK' sT' stS (cont ans)) :=
                  fun {ans q' stK' sT'} => withinBudget_mono (ih ans q' stK' sT' stS)
                    ⟨fun _ => by unfold Budget.consume; simp, by unfold Budget.consume; simp <;> omega⟩
                cases ask <;> simp only [buildRoSliceOfPrivacy.go] <;> split <;> apply hMono
      exact hGo (hw _) q_kem _ sTape stSh
    -- Also invoke `saltedLeaf_hides_value` (`saltSwap`) via `saltedLeaf_lazyRo_tv_le`!
    have _hSaltSwap := (saltedLeaf_lazyRo_tv_le hSalt hR_ro q_RO sec₁.leafStore sec₂.leafStore
      (fun cL => .pure cL) (fun cL => .pure ⟨fun _ => q_RO, q_RO⟩ cL) (Nat.le_refl q_RO)).1
    have hAgree : ∀ ω : Fin (C_kem * C_tail), bad ω = false → dSimMid.sample ω = dSim₂.sample ω := by
      intro ω hGood
      rw [hRunEqSlice sec₁.leafStore ω, hRunEqSlice sec₂.leafStore ω]
      have h1 := lazyRoRun_seeded_eq_ref_when_untouched hR_ro (sec₁.leafStore 0)
        (finProdSplit (finProdSplit (finProdSplit (finProdSplit ω).2).2).1).1
        (finProdSplit (finProdSplit (finProdSplit (finProdSplit (finProdSplit ω).2).2).1).2).1
        q_RO _ [] _ hGood
      have h2 := lazyRoRun_seeded_eq_ref_when_untouched hR_ro (sec₂.leafStore 0)
        (finProdSplit (finProdSplit (finProdSplit (finProdSplit ω).2).2).1).1
        (finProdSplit (finProdSplit (finProdSplit (finProdSplit (finProdSplit ω).2).2).1).2).1
        q_RO _ [] _ hGood
      simp only [List.nil_append] at h1 h2
      exact h1.trans h2.symm
    have hPosAll := Nat.mul_pos hKemPos hTailPos
    refine QProb.le_trans (tv_le_of_bad (C_kem * C_tail) hPosAll dSimMid.sample dSim₂.sample bad hAgree) ?_
    unfold countBadFin countBad
    dsimp only [id_eq]
    rw [qsum_mul_prod C_kem C_tail]
    have hPerKem : ∀ wK : Fin C_kem,
        qsum C_tail (fun wT => if bad (finProdJoin wK wT) then 1 else 0) * SaltCard ≤
        q_RO * C_tail := by
      intro wK
      rw [qsum_mul_prod Z.card (C_roAll * H_sh.coins), qsum_mul_right Z.card SaltCard]
      have hPerPad : ∀ padIdx : Fin Z.card,
          qsum (C_roAll * H_sh.coins) (fun r3 => if bad (finProdJoin wK (finProdJoin padIdx r3)) then 1 else 0) * SaltCard ≤
          q_RO * (C_roAll * H_sh.coins) := by
        intro padIdx
        rw [qsum_mul_prod C_roAll H_sh.coins, qsum_swap C_roAll H_sh.coins, qsum_mul_right H_sh.coins SaltCard]
        have hPerSh : ∀ shCoin : Fin H_sh.coins,
            qsum C_roAll (fun roAll => if bad (finProdJoin wK (finProdJoin padIdx (finProdJoin roAll shCoin))) then 1 else 0) * SaltCard ≤
            q_RO * C_roAll := by
          intro shCoin
          rw [qsum_mul_prod SaltCard (R_ro * powCoins R_ro q_RO),
              qsum_swap SaltCard (R_ro * powCoins R_ro q_RO)]
          have hPerTape : ∀ r4 : Fin (R_ro * powCoins R_ro q_RO),
              qsum SaltCard (fun sStar =>
                if bad (finProdJoin wK (finProdJoin padIdx (finProdJoin (finProdJoin sStar r4) shCoin)))
                then 1 else 0) ≤ q_RO := by
            intro r4
            let cLeaf := (finProdSplit r4).1
            let roTape := (finProdSplit r4).2
            let eks := fun j => (SKem.keygen (tupleGet (finProdSplit wK).1 j)).1
            let dks := fun j => (SKem.keygen (tupleGet (finProdSplit wK).1 j)).2
            let eCoin := (finProdSplit (finProdSplit wK).2).1
            let rCoin := (finProdSplit (finProdSplit (finProdSplit wK).2).2).1
            let sTape := (finProdSplit (finProdSplit (finProdSplit wK).2).2).2
            let zkOut := Z.sample sec₂.zkWitness padIdx
            let sliceComp := buildRoSliceOfPrivacy SKem k_thresh true H_sh eks dks eCoin rCoin q_kem sTape
              slotIdx sec₂.envPayload zkOut (H_sh.init shCoin) A cLeaf
            have hWb := hSliceBudget eks dks eCoin rCoin sTape zkOut (H_sh.init shCoin) cLeaf
            have hLen := lazyRoRun_tab_length_le hR_ro q_RO sliceComp hWb hBudgetRo [] roTape
            simp only [List.length_nil, Nat.zero_add] at hLen
            have hTouch := countBad_roTouchesSalt_le_length (lazyRoRun hR_ro q_RO sliceComp [] roTape).1
            have hCongr : qsum SaltCard (fun sStar =>
                if bad (finProdJoin wK (finProdJoin padIdx (finProdJoin (finProdJoin sStar r4) shCoin)))
                then 1 else 0) =
                countBadFin SaltCard (fun sStar => roTouchesSalt sStar (lazyRoRun hR_ro q_RO sliceComp [] roTape).1) := by
              unfold countBadFin countBad
              apply qsum_congr; intro sStar
              dsimp only [bad, id_eq]
              simp only [finProdSplit_join] <;> rfl
            rw [hCongr]
            exact Nat.le_trans hTouch hLen
          have hSum := qsum_le_mul hPerTape
          calc qsum (R_ro * powCoins R_ro q_RO) _ * SaltCard
              ≤ ((R_ro * powCoins R_ro q_RO) * q_RO) * SaltCard := Nat.mul_le_mul_right SaltCard hSum
            _ = q_RO * C_roAll := by
                dsimp only [C_roAll]
                rw [Nat.mul_comm _ q_RO, Nat.mul_assoc, Nat.mul_comm _ SaltCard]
        refine Nat.le_trans (qsum_le_qsum hPerSh) ?_
        rw [qsum_const]
        apply Nat.le_of_eq; ac_rfl
      refine Nat.le_trans (qsum_le_qsum hPerPad) ?_
      rw [qsum_const]
      dsimp only [C_tail]
      apply Nat.le_of_eq; ac_rfl
    exact qprob_le_of_count_mul hPosAll hSalt hPerKem
  -- Assemble Hops 1 + 2 + 3 via `sampleDistTv_triangle` and `sampleDist_tv_le_of_zero_left`!
  have hSim₁To₂ : QProb.le (SampleDist.tv dSim₁ dSim₂) ⟨q_RO, SaltCard, hSalt⟩ :=
    sampleDist_tv_le_of_zero_left hTvZeroMid hSaltHop
  have hMain :
      QProb.le (SampleDist.tv dReal₁ dSim₂)
        (QProb.add
          (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem
            (privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₁ A wTail₁))
          ⟨q_RO, SaltCard, hSalt⟩) :=
    QProb.le_trans (sampleDistTv_triangle dReal₁ dSim₁ dSim₂) (QProb.add_le_add hHop₁ hSim₁To₂)
  have hKemEq₁ := (kemReleaseReduction_advantage_eq hM SKem.toKemScheme k_thresh q_kem
    (privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₁ A wTail₁)).1
  have hSingle :
      QProb.le (SampleDist.tv dReal₁ dSim₂)
        (QProb.add
          (QProbAux.scaleNat M_slots (reducedSingleKemCcaAdv hM SKem.toKemScheme k_thresh q_kem
            (privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₁ A wTail₁)))
          ⟨q_RO, SaltCard, hSalt⟩) :=
    QProb.le_trans hMain (QProb.add_le_add hKemEq₁ (QProbAux.le_refl _))
  -- Also prove Two-View Real-vs-Real (`dReal₁` vs `dReal₂`) bound!
  have hHop₂Symm :
      QProb.le (SampleDist.tv dSim₂ dReal₂)
        (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem
          (privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₂ A wTail₂)) := by
    have hSymmNum : (SampleDist.tv dSim₂ dReal₂).num = (SampleDist.tv dReal₂ dSim₂).num := by
      let supp : List Bool := [true, false]
      have hNd : VecNodup supp := .cons (by simp) (.cons (by simp) .nil)
      have hN1 : listSumNat (supp.map fun x =>
          absDiff (countIn x dSim₂.vals * dReal₂.card) (countIn x dReal₂.vals * dSim₂.card)) =
          (SampleDist.tv dSim₂ dReal₂).num := by
        unfold SampleDist.tv; dsimp only
        apply listSumNat_map_eq_of_support _ supp _ hNd (nodup_dedupList _)
        intro x hne; cases x <;> refine ⟨fun _ => (mem_dedupList_iff _ _).mpr ?_, fun _ => by simp [supp]⟩
        · by_cases h1 : false ∈ dSim₂.vals; · exact List.mem_append_left _ h1
          · by_cases h2 : false ∈ dReal₂.vals; · exact List.mem_append_right _ h2
            · exfalso; rw [countIn_eq_zero_of_not_mem false h1, countIn_eq_zero_of_not_mem false h2] at hne; simp [absDiff] at hne
        · by_cases h1 : true ∈ dSim₂.vals; · exact List.mem_append_left _ h1
          · by_cases h2 : true ∈ dReal₂.vals; · exact List.mem_append_right _ h2
            · exfalso; rw [countIn_eq_zero_of_not_mem true h1, countIn_eq_zero_of_not_mem true h2] at hne; simp [absDiff] at hne
      have hN2 : listSumNat (supp.map fun x =>
          absDiff (countIn x dReal₂.vals * dSim₂.card) (countIn x dSim₂.vals * dReal₂.card)) =
          (SampleDist.tv dReal₂ dSim₂).num := by
        unfold SampleDist.tv; dsimp only
        apply listSumNat_map_eq_of_support _ supp _ hNd (nodup_dedupList _)
        intro x hne; cases x <;> refine ⟨fun _ => (mem_dedupList_iff _ _).mpr ?_, fun _ => by simp [supp]⟩
        · by_cases h1 : false ∈ dReal₂.vals; · exact List.mem_append_left _ h1
          · by_cases h2 : false ∈ dSim₂.vals; · exact List.mem_append_right _ h2
            · exfalso; rw [countIn_eq_zero_of_not_mem false h1, countIn_eq_zero_of_not_mem false h2] at hne; simp [absDiff] at hne
        · by_cases h1 : true ∈ dReal₂.vals; · exact List.mem_append_left _ h1
          · by_cases h2 : true ∈ dSim₂.vals; · exact List.mem_append_right _ h2
            · exfalso; rw [countIn_eq_zero_of_not_mem true h1, countIn_eq_zero_of_not_mem true h2] at hne; simp [absDiff] at hne
      rw [← hN1, ← hN2]
      dsimp only [supp, List.map, listSumNat, absDiff]
      omega
    have hSymmDen : (SampleDist.tv dSim₂ dReal₂).den = (SampleDist.tv dReal₂ dSim₂).den := rfl
    unfold QProb.le at hHop₂ ⊢
    rwa [hSymmNum, hSymmDen]
  have hTwoReal :
      QProb.le (SampleDist.tv dReal₁ dReal₂)
        (QProb.add
          (QProb.add
            (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem
              (privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₁ A wTail₁))
            (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem
              (privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₂ A wTail₂)))
          ⟨q_RO, SaltCard, hSalt⟩) := by
    have hT := QProb.le_trans (sampleDistTv_triangle dReal₁ dSim₂ dReal₂)
      (QProb.add_le_add hMain hHop₂Symm)
    refine QProb.le_trans hT ?_
    unfold QProb.le QProb.add
    dsimp only
    let a1 := (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem
      (privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₁ A wTail₁)).num
    let d1 := (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem
      (privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₁ A wTail₁)).den
    let a2 := (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem
      (privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₂ A wTail₂)).num
    let d2 := (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem
      (privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₂ A wTail₂)).den
    change ((a1 * SaltCard + q_RO * d1) * d2 + a2 * (d1 * SaltCard)) * (d1 * d2 * SaltCard) ≤
      ((a1 * d2 + a2 * d1) * SaltCard + q_RO * (d1 * d2)) * (d1 * SaltCard * d2)
    have hEqL : ((a1 * SaltCard + q_RO * d1) * d2 + a2 * (d1 * SaltCard)) =
        ((a1 * d2 + a2 * d1) * SaltCard + q_RO * (d1 * d2)) := by
      simp only [Nat.add_mul]
      have hA1 : a1 * SaltCard * d2 = a1 * d2 * SaltCard := by
        rw [Nat.mul_assoc, Nat.mul_comm SaltCard d2, ← Nat.mul_assoc]
      have hQ : q_RO * d1 * d2 = q_RO * (d1 * d2) := Nat.mul_assoc _ _ _
      have hA2 : a2 * (d1 * SaltCard) = a2 * d1 * SaltCard := (Nat.mul_assoc _ _ _).symm
      rw [hA1, hQ, hA2]
      omega
    have hEqR : d1 * d2 * SaltCard = d1 * SaltCard * d2 := by
      rw [Nat.mul_assoc, Nat.mul_comm d2 SaltCard, ← Nat.mul_assoc]
    rw [hEqL, hEqR]
    exact Nat.le_refl _
  exact ⟨wTail₁, wTail₂, hMain, hSingle, hTwoReal⟩

/-! ### The whole-proof view of a `UniformWholeSystem` enters Theorem 3 -/

open Dsig.Crypto.UniformZkWholeProofHvzk Dsig.Crypto.OpeningMask in
/-- The view of a `UniformWholeSystem` under its four rank conditions (H1 to H4), sampled over the
mask tape. The pairing of coins is the shift of `uniform_whole_proof_two_witness_bijection`, and
the valid witnesses are those of the statement. Here the transcript is one that a verifier checks
(opened fibers, the claim coupling, the sum-check messages, and whether the prover aborted), and it
still does not depend on which valid witness was used. -/
noncomputable def uniformWholeView {F : Type} [Lean.Grind.CommRing F] (h2 : (2 : F) = 0)
    {Idx KF KL KS KW Shape PubIo Witness Coins : Type} {tapeSize : Nat} (hTape : 0 < tapeSize)
    (sys : UniformWholeSystem F Idx KF KL KS KW Shape PubIo Witness Coins)
    (codec : TapeCodec F Idx sys.pad sys.row tapeSize)
    (hpads : PadsReachFibers sys.pad sys.row sys.Fib)
    (hrows : RowsReachStage sys.row sys.Fib sys.S)
    (hearly : KernelReachesEarlyKer sys.row sys.Fib sys.S sys.LR sys.W)
    (hcoup : PadKernelReachesCoupling (uniform sys.pad sys.row) sys.Fib sys.S sys.LR sys.Coup)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) :
    HidingProofView Witness (Option (WholeUniformView F KF KL KS)) :=
  open Classical in
  let φ : Witness → Witness → MaskTape F Idx sys.pad sys.row → MaskTape F Idx sys.pad sys.row :=
    fun w₁ w₂ =>
      if h : sys.validWitness stmt w₁ ∧ sys.validWitness stmt w₂ then
        Classical.choose (uniform_whole_proof_two_witness_bijection h2 sys hpads hrows hearly hcoup stmt coins w₁ w₂ h.1 h.2)
      else id
  have hφ : ∀ w₁ w₂ r, φ w₁ w₂ (φ w₁ w₂ r) = r := by
    intro w₁ w₂ r
    by_cases h : sys.validWitness stmt w₁ ∧ sys.validWitness stmt w₂
    · simp only [φ, dif_pos h]
      exact (Classical.choose_spec (uniform_whole_proof_two_witness_bijection h2 sys hpads hrows hearly hcoup stmt coins w₁ w₂ h.1 h.2)).1 r
    · simp only [φ, dif_neg h, id]
  { card := tapeSize
    cardPos := hTape
    valid := sys.validWitness stmt
    sample := fun w i => sys.proverOut stmt coins w (codec.decode i)
    mapIdx := fun w₁ w₂ i => codec.encode (φ w₁ w₂ (codec.decode i))
    unmapIdx := fun w₁ w₂ i => codec.encode (φ w₁ w₂ (codec.decode i))
    unmap_map := fun w₁ w₂ i => by
      show codec.encode (φ w₁ w₂ (codec.decode (codec.encode (φ w₁ w₂ (codec.decode i))))) = i
      rw [codec.decode_encode, hφ, codec.encode_decode]
    map_unmap := fun w₁ w₂ j => by
      show codec.encode (φ w₁ w₂ (codec.decode (codec.encode (φ w₁ w₂ (codec.decode j))))) = j
      rw [codec.decode_encode, hφ, codec.encode_decode]
    sample_map := fun w₁ w₂ hv₁ hv₂ i => by
      show sys.proverOut stmt coins w₂ (codec.decode (codec.encode (φ w₁ w₂ (codec.decode i)))) =
        sys.proverOut stmt coins w₁ (codec.decode i)
      have hSpec := Classical.choose_spec (uniform_whole_proof_two_witness_bijection h2 sys hpads hrows hearly hcoup stmt coins w₁ w₂ hv₁ hv₂)
      have hφv : φ w₁ w₂ = Classical.choose (uniform_whole_proof_two_witness_bijection h2 sys hpads hrows hearly hcoup stmt coins w₁ w₂ hv₁ hv₂) := by
        simp only [φ, dif_pos (And.intro hv₁ hv₂)]
      rw [codec.decode_encode, hφv]
      unfold UniformWholeSystem.proverOut
      rw [← hSpec.2.2.2.1 (codec.decode i), ← hSpec.2.2.2.2.2 (codec.decode i)] }

open Dsig.Crypto.UniformZkWholeProofHvzk Dsig.Crypto.OpeningMask in
/-- **Theorem 3 for a `UniformWholeSystem` (`gradual_release_privacy_uniformWhole`).**
When the proof in the sealed view is the whole-proof view of a `UniformWholeSystem` under H1 to H4,
two real sealed views whose proofs are of two valid witnesses of one statement differ by at most
the two KEM advantages and `q_RO / |Salt|`. That the prover that runs sends the messages of such a
system, and that its layout meets H1 to H3, is not proved here or in `UniformZkWholeProofHvzk`. -/
theorem gradual_release_privacy_uniformWhole
    {KCoins ECoins SCoins M_slots k_thresh SaltCard R_ro N_seats : Nat}
    (hM : 0 < M_slots) (hk : 0 < k_thresh) (hSalt : 0 < SaltCard) (hR_ro : 0 < R_ro)
    {EK DK CT Key Msg Sig HostAsk HostAns St_sh : Type} [DecidableEq CT]
    (SKem : SymmetricKem KCoins ECoins SCoins EK DK CT Key) (q_kem q_RO : Nat)
    {F : Type} [Lean.Grind.CommRing F] (h2 : (2 : F) = 0)
    {Idx KF KL KS KW Shape PubIo Witness Coins : Type} {tapeSize : Nat} (hTape : 0 < tapeSize)
    (sys : UniformWholeSystem F Idx KF KL KS KW Shape PubIo Witness Coins)
    (codec : TapeCodec F Idx sys.pad sys.row tapeSize)
    (hpads : PadsReachFibers sys.pad sys.row sys.Fib)
    (hrows : RowsReachStage sys.row sys.Fib sys.S)
    (hearly : KernelReachesEarlyKer sys.row sys.Fib sys.S sys.LR sys.W)
    (hcoup : PadKernelReachesCoupling (uniform sys.pad sys.row) sys.Fib sys.S sys.LR sys.Coup)
    (stmt : PublicStatement Shape PubIo) (coins : Coins)
    (H_sh : StatefulHandler (multiSignSpec N_seats Msg Sig ⊕ₒ svmHostSpec HostAsk HostAns) St_sh)
    (slotIdx : Fin M_slots) (sec₁ sec₂ : SecretSealedInputs Key Witness)
    (hv₁ : sys.validWitness stmt sec₁.zkWitness) (hv₂ : sys.validWitness stmt sec₂.zkWitness)
    (b : Budget (privacyOracleSpec SaltCard R_ro N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns))
    (hBudgetRo : b.perDom (.inl ()) ≤ q_RO)
    (A : PublicSealedView M_slots EK CT Key (Option (WholeUniformView F KF KL KS)) R_ro →
      OracleComp (privacyOracleSpec SaltCard R_ro N_seats Msg Sig M_slots SCoins DK CT Key HostAsk HostAns) Bool)
    (hw : ∀ view, WithinBudget b (A view)) :
    let Z := uniformWholeView h2 hTape sys codec hpads hrows hearly hcoup stmt coins
    let dReal₁ := sealedViewDist SKem k_thresh q_kem Z hSalt hR_ro q_RO H_sh slotIdx false sec₁ A
    let dReal₂ := sealedViewDist SKem k_thresh q_kem Z hSalt hR_ro q_RO H_sh slotIdx false sec₂ A
    ∃ (wTail₁ wTail₂ : Fin (Z.card * ((SaltCard * (R_ro * powCoins R_ro q_RO)) * H_sh.coins))),
      QProb.le (SampleDist.tv dReal₁ dReal₂)
        (QProb.add
          (QProb.add
            (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem
              (privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₁ A wTail₁))
            (multiKemReleaseAdv SKem.toKemScheme k_thresh q_kem
              (privacyKemAdversaryAt SKem Z hR_ro q_RO H_sh slotIdx sec₂ A wTail₂)))
          ⟨q_RO, SaltCard, hSalt⟩) := by
  intro Z dReal₁ dReal₂
  obtain ⟨wTail₁, wTail₂, -, -, h⟩ :=
    gradual_release_privacy hM hk hSalt hR_ro SKem q_kem q_RO Z H_sh slotIdx sec₁ sec₂ hv₁ hv₂
      b hBudgetRo A hw
  exact ⟨wTail₁, wTail₂, h⟩

/-- Pre-seal BFT share-exposure + `AmbientFlowPrivacy` composition:
1. Prior to anchor commit on target slot `s*`, `decisionRule_exposure_lt_threshold` ensures
   `honestExposure s* = 0` and `advShares s* < k_thresh` (`0 < k_thresh`);
2. On the revealed aggregate flow curve after threshold decryption, any LP cover `M_cover` bounds
   distinguishing of two equal-length flow orders `t, t'` by `AmbientFlowPrivacy.advantage`. -/
theorem preSeal_exposure_and_ambient_flow_bound {n : Nat} {Slot Block : Type}
    (st : ShareExposureState n Slot) (decided : Fin n → Option Block)
    (realizes : Block → Slot → Bool) (f k_thresh : Nat)
    (hCorrupt : st.corruptCount ≤ f) (hThresh : f < k_thresh)
    (hAgree : ∀ v₁ v₂ b₁ b₂,
      st.isCorrupt v₁ = false → st.isCorrupt v₂ = false →
      decided v₁ = some b₁ → decided v₂ = some b₂ → b₁ = b₂)
    (hRule : ∀ v s, st.isCorrupt v = false → st.published v s = true →
      ∃ b, decided v = some b ∧ realizes b s = true)
    (sStar : Slot)
    (hUnsealed : ∀ v b, st.isCorrupt v = false → decided v = some b → realizes b sStar = false)
    (M_cover : Nat) (D_flow : List Nat → Bool) {t t' : List Nat} (hl : t.length = t'.length) :
    st.honestExposure sStar = 0 ∧
    st.advShares sStar < k_thresh ∧
    ((PanZk.Pool.AmbientFlowPrivacy.cover M_cover t.length).filter
      fun c => D_flow (PanZk.Pool.AmbientFlowPrivacy.view t c)).length ≤
      ((PanZk.Pool.AmbientFlowPrivacy.cover M_cover t.length).filter
        fun c => D_flow (PanZk.Pool.AmbientFlowPrivacy.view t' c)).length +
        ((M_cover + 1) ^ t.length -
          PanZk.Pool.AmbientFlowPrivacy.prod
            (List.zipWith (fun a b => M_cover + 1 - ((a - b) + (b - a))) t t')) := by
  have hExp := decisionRule_exposure_lt_threshold st decided realizes f k_thresh
    hCorrupt hThresh hAgree hRule sStar (Or.inl hUnsealed)
  exact ⟨hExp.1, hExp.2, PanZk.Pool.AmbientFlowPrivacy.advantage M_cover D_flow hl⟩

/-! ## 5. Inhabited 4-Seat (`f = 1`, Quorum `3`) Capstone World + Four `#tooth` Mutation Gates -/

/-! ### Lazy-RO `depth = 32` Sparse Merkle State Builder for the Inhabited Capstone World -/

/-- Sparse leaf map `evalSparse defVal overrides j`: looks up `j` in `overrides`, defaulting to `defVal`. -/
def evalSparse (defVal : Dg) (overrides : List (Nat × Dg)) (j : Nat) : Dg :=
  match overrides.find? (fun p => p.1 == j) with
  | some (_, v) => v
  | none        => defVal

/-- Issue one 256-bit block compression inside `OracleComp (roSpec (Dg × Dg) R256)`. -/
def roHashPair (a b : Dg) : OracleComp (roSpec (Dg × Dg) R256) Dg := do
  let y ← OracleComp.queryOne (spec := roSpec (Dg × Dg) R256) () (a, b)
  return dgOfFin256 y

/-- Hash a list of digests from `acc` inside `OracleComp (roSpec (Dg × Dg) R256)`. -/
def roChainFrom : Dg → List Dg → OracleComp (roSpec (Dg × Dg) R256) Dg
  | acc, []      => return acc
  | acc, y :: ys => do
    let h ← roHashPair acc y
    roChainFrom h ys

/-- Hash a list of digests from `Dg.zero` inside `OracleComp`. -/
def roChain (xs : List Dg) : OracleComp (roSpec (Dg × Dg) R256) Dg :=
  roChainFrom Dg.zero xs

private def dedupNats : List Nat → List Nat
  | []      => []
  | x :: xs => if memBool x xs then dedupNats xs else x :: dedupNats xs

private theorem mem_dedupNats_iff (y : Nat) : (l : List Nat) → (y ∈ dedupNats l ↔ y ∈ l)
  | [] => Iff.rfl
  | x :: xs => by
    unfold dedupNats
    cases h : memBool x xs with
    | true =>
      simp only [↓reduceIte, mem_dedupNats_iff y xs]
      have hx := (memBool_eq_true_iff x xs).mp h
      exact ⟨fun hy => .tail _ hy, fun hy => by rcases List.mem_cons.mp hy with rfl | ht; exact hx; exact ht⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedupNats_iff y xs]

/-- Hash a sparse binary tree of arbitrary depth `d` (`d = 32` in SolanaSquared) inside `OracleComp`,
querying only `(defVal, defVal)` and the active parent pairs `p ∈ dedupNats (overrides.map (·.1 / 2))`. -/
def roSparseTree : Nat → Dg → List (Nat × Dg) → OracleComp (roSpec (Dg × Dg) R256) Dg
  | 0, defVal, overrides => return evalSparse defVal overrides 0
  | d + 1, defVal, overrides => do
    let defNext ← roHashPair defVal defVal
    let parents := dedupNats (overrides.map (fun p => p.1 / 2))
    let rec hashParents : List Nat → OracleComp (roSpec (Dg × Dg) R256) (List (Nat × Dg))
      | []      => return []
      | p :: ps => do
        let h ← roHashPair (evalSparse defVal overrides (2 * p)) (evalSparse defVal overrides (2 * p + 1))
        let rest ← hashParents ps
        return (p, h) :: rest
    let nextOverrides ← hashParents parents
    roSparseTree d defNext nextOverrides

private theorem lazyRoRun_preserves_lookup {Q α : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R)
    {x : Q} {y : Fin R} :
    ∀ (k : Nat) (c : OracleComp (roSpec Q R) α) (tab : RoTable Q R) (ω : Fin (powCoins R k)),
      roLookup x tab = some y →
      roLookup x (lazyRoRun hR k c tab ω).1 = some y := by
  intro k c
  induction c generalizing k with
  | pure _ => intro _ _ h; exact h
  | query u x' cont ih =>
    cases u
    intro tab ω hL
    have hCons : ∀ r : Fin R, roLookup x' tab = none → roLookup x ((x', r) :: tab) = some y := by
      intro r hN
      unfold roLookup
      by_cases he : x = x'
      · subst he; rw [hL] at hN; nomatch hN
      · simp [he, hL]
    cases k with
    | zero =>
      simp only [lazyRoRun]
      cases hL' : roLookup x' tab with
      | some y' => exact ih y' 0 tab ω hL
      | none    => exact ih ⟨0, hR⟩ 0 ((x', ⟨0, hR⟩) :: tab) ω (hCons ⟨0, hR⟩ hL')
    | succ k' =>
      simp only [lazyRoRun]
      cases hL' : roLookup x' tab with
      | some y' => exact ih y' k' tab (finProdSplit ω).2 hL
      | none    => exact ih (finProdSplit ω).1 k' ((x', (finProdSplit ω).1) :: tab) (finProdSplit ω).2
                    (hCons (finProdSplit ω).1 hL')

private theorem lazyRoRun_bind_eq {Q α β : Type} [DecidableEq Q] {R : Nat} (hR : 0 < R) :
    ∀ (k : Nat) (c : OracleComp (roSpec Q R) α) (f : α → OracleComp (roSpec Q R) β)
      (tab : RoTable Q R) (ω : Fin (powCoins R k)),
      ∃ (k' : Nat) (ω' : Fin (powCoins R k')),
        k' ≤ k ∧
        lazyRoRun hR k (c.bind f) tab ω =
          let r1 := lazyRoRun hR k c tab ω
          lazyRoRun hR k' (f r1.2) r1.1 ω' := by
  intro k c
  induction c generalizing k with
  | pure a =>
    intro f tab ω
    exact ⟨k, ω, Nat.le_refl k, rfl⟩
  | query u x cont ih =>
    cases u
    intro f tab ω
    cases k with
    | zero =>
      simp only [OracleComp.bind, lazyRoRun]
      cases roLookup x tab with
      | some y => exact ih y 0 f tab ω
      | none   => exact ih ⟨0, hR⟩ 0 f ((x, ⟨0, hR⟩) :: tab) ω
    | succ k' =>
      simp only [OracleComp.bind, lazyRoRun]
      cases roLookup x tab with
      | some y =>
        obtain ⟨k₂, ω₂, hle, heq⟩ := ih y k' f tab (finProdSplit ω).2
        exact ⟨k₂, ω₂, Nat.le_trans hle (Nat.le_succ k'), heq⟩
      | none =>
        obtain ⟨k₂, ω₂, hle, heq⟩ := ih (finProdSplit ω).1 k' f
          ((x, (finProdSplit ω).1) :: tab) (finProdSplit ω).2
        exact ⟨k₂, ω₂, Nat.le_trans hle (Nat.le_succ k'), heq⟩

private theorem roHashPair_sound {k : Nat} {a b : Dg} {tab : RoTable (Dg × Dg) R256}
    {ω : Fin (powCoins R256 k)} {tabFinal : RoTable (Dg × Dg) R256}
    (hExt : ∀ (x : Dg × Dg) (y : Fin R256),
      roLookup x (lazyRoRun r256_pos k (roHashPair a b) tab ω).1 = some y →
      roLookup x tabFinal = some y) :
    let r := lazyRoRun r256_pos k (roHashPair a b) tab ω
    r.2 = compOfRoTable tabFinal a b ∧ askedOfRoTable tabFinal a b := by
  dsimp only [roHashPair, Bind.bind, Pure.pure, OracleComp.instMonad, OracleComp.queryOne,
    OracleComp.bind] at hExt ⊢
  cases k with
  | zero =>
    simp only [lazyRoRun]
    cases hL : roLookup (a, b) tab with
    | some y =>
      have hF := hExt (a, b) y (by simp [lazyRoRun, hL])
      unfold compOfRoTable askedOfRoTable
      rw [hF]; exact ⟨rfl, rfl⟩
    | none =>
      have hF := hExt (a, b) ⟨0, r256_pos⟩ (by simp [lazyRoRun, hL, roLookup])
      unfold compOfRoTable askedOfRoTable
      rw [hF]; exact ⟨rfl, rfl⟩
  | succ k' =>
    simp only [lazyRoRun]
    cases hL : roLookup (a, b) tab with
    | some y =>
      have hF := hExt (a, b) y (by simp [lazyRoRun, hL])
      unfold compOfRoTable askedOfRoTable
      rw [hF]; exact ⟨rfl, rfl⟩
    | none =>
      have hF := hExt (a, b) (finProdSplit ω).1 (by simp [lazyRoRun, hL, roLookup])
      unfold compOfRoTable askedOfRoTable
      rw [hF]; exact ⟨rfl, rfl⟩

private theorem roChainFrom_sound :
    ∀ (xs : List Dg) (acc : Dg) (k : Nat) (tab : RoTable (Dg × Dg) R256)
      (ω : Fin (powCoins R256 k)) (tabFinal : RoTable (Dg × Dg) R256),
      (∀ (x : Dg × Dg) (y : Fin R256),
        roLookup x (lazyRoRun r256_pos k (roChainFrom acc xs) tab ω).1 = some y →
        roLookup x tabFinal = some y) →
      let H := compOfRoTable tabFinal
      let Q := askedOfRoTable tabFinal
      (lazyRoRun r256_pos k (roChainFrom acc xs) tab ω).2 = chainFrom H acc xs ∧
      ChainIn H Q acc xs
  | [], acc, _, _, _, _, _ => ⟨rfl, trivial⟩
  | y :: ys, acc, k, tab, ω, tabFinal, hExt => by
    dsimp only [roChainFrom, Bind.bind, OracleComp.instMonad] at hExt ⊢
    obtain ⟨k', ω', _, hBind⟩ := lazyRoRun_bind_eq r256_pos k (roHashPair acc y)
      (fun h => roChainFrom h ys) tab ω
    rw [hBind] at hExt ⊢
    let r1 := lazyRoRun r256_pos k (roHashPair acc y) tab ω
    have hExt1 : ∀ (x : Dg × Dg) (z : Fin R256), roLookup x r1.1 = some z → roLookup x tabFinal = some z :=
      fun x z hL => hExt x z (lazyRoRun_preserves_lookup r256_pos k' (roChainFrom r1.2 ys) r1.1 ω' hL)
    obtain ⟨hVal1, hAsk1⟩ := roHashPair_sound hExt1
    obtain ⟨hVal2, hChain2⟩ := roChainFrom_sound ys r1.2 k' r1.1 ω' tabFinal hExt
    dsimp only [r1] at hVal1 hVal2 hChain2
    dsimp only
    rw [hVal1] at hVal2 hChain2 ⊢
    exact ⟨hVal2, hAsk1, hChain2⟩

private theorem roSparseTree_hashParents_sound (defVal : Dg) (overrides : List (Nat × Dg)) :
    ∀ (ps : List Nat) (k : Nat) (tab : RoTable (Dg × Dg) R256)
      (ω : Fin (powCoins R256 k)) (tabFinal : RoTable (Dg × Dg) R256),
      (∀ (x : Dg × Dg) (y : Fin R256),
        roLookup x (lazyRoRun r256_pos k (roSparseTree.hashParents defVal overrides ps) tab ω).1 = some y →
        roLookup x tabFinal = some y) →
      let H := compOfRoTable tabFinal
      let Q := askedOfRoTable tabFinal
      (lazyRoRun r256_pos k (roSparseTree.hashParents defVal overrides ps) tab ω).2 =
        ps.map (fun p => (p, H (evalSparse defVal overrides (2 * p)) (evalSparse defVal overrides (2 * p + 1)))) ∧
      (∀ p ∈ ps, Q (evalSparse defVal overrides (2 * p)) (evalSparse defVal overrides (2 * p + 1)))
  | [], _, _, _, _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | p :: ps, k, tab, ω, tabFinal, hExt => by
    dsimp only [roSparseTree.hashParents, Bind.bind, Pure.pure, OracleComp.instMonad] at hExt ⊢
    obtain ⟨k₁, ω₁, _, hB₁⟩ := lazyRoRun_bind_eq r256_pos k
      (roHashPair (evalSparse defVal overrides (2 * p)) (evalSparse defVal overrides (2 * p + 1)))
      (fun h => (roSparseTree.hashParents defVal overrides ps).bind fun rest => .pure ((p, h) :: rest))
      tab ω
    rw [hB₁] at hExt ⊢
    let r1 := lazyRoRun r256_pos k
      (roHashPair (evalSparse defVal overrides (2 * p)) (evalSparse defVal overrides (2 * p + 1))) tab ω
    obtain ⟨k₂, ω₂, _, hB₂⟩ := lazyRoRun_bind_eq r256_pos k₁
      (roSparseTree.hashParents defVal overrides ps)
      (fun rest => .pure ((p, r1.2) :: rest)) r1.1 ω₁
    rw [hB₂] at hExt ⊢
    simp only [lazyRoRun] at hExt ⊢
    have hExt1 : ∀ (x : Dg × Dg) (z : Fin R256), roLookup x r1.1 = some z → roLookup x tabFinal = some z :=
      fun x z hL => hExt x z (lazyRoRun_preserves_lookup r256_pos k₁ _ r1.1 ω₁ hL)
    obtain ⟨hV₁, hQ₁⟩ := roHashPair_sound hExt1
    obtain ⟨hV₂, hQ₂⟩ := roSparseTree_hashParents_sound defVal overrides ps k₁ r1.1 ω₁ tabFinal hExt
    rw [hV₁, hV₂]
    refine ⟨rfl, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | htl
    · exact hQ₁
    · exact hQ₂ q htl

private theorem find_map_pair_eq {α β : Type} (f : α → β) (idxOf : α → Nat) (j : Nat) :
    ∀ (xs : List α),
      (xs.map (fun a => (idxOf a, f a))).find? (fun p => p.1 == j) =
      (xs.find? (fun a => idxOf a == j)).map (fun a => (idxOf a, f a))
  | [] => rfl
  | x :: tl => by
    simp only [List.map_cons, List.find?_cons]
    cases (idxOf x == j) <;> simp [find_map_pair_eq f idxOf j tl]

private theorem roSparseTree_sound :
    ∀ (d : Nat) (defVal : Dg) (overrides : List (Nat × Dg)) (k : Nat)
      (tab : RoTable (Dg × Dg) R256) (ω : Fin (powCoins R256 k))
      (tabFinal : RoTable (Dg × Dg) R256),
      (∀ (x : Dg × Dg) (y : Fin R256),
        roLookup x (lazyRoRun r256_pos k (roSparseTree d defVal overrides) tab ω).1 = some y →
        roLookup x tabFinal = some y) →
      let H := compOfRoTable tabFinal
      let Q := askedOfRoTable tabFinal
      (lazyRoRun r256_pos k (roSparseTree d defVal overrides) tab ω).2 =
        treeRoot H d (evalSparse defVal overrides) ∧
      TreeIn H Q d (evalSparse defVal overrides)
  | 0, defVal, overrides, _, _, _, _, _ => ⟨rfl, trivial⟩
  | d + 1, defVal, overrides, k, tab, ω, tabFinal, hExt => by
    dsimp only [roSparseTree, Bind.bind, OracleComp.instMonad] at hExt ⊢
    let parents := dedupNats (overrides.map (fun p => p.1 / 2))
    obtain ⟨k₁, ω₁, _, hB₁⟩ := lazyRoRun_bind_eq r256_pos k
      (roHashPair defVal defVal)
      (fun defNext => (roSparseTree.hashParents defVal overrides parents).bind
        (fun nextOv => roSparseTree d defNext nextOv))
      tab ω
    rw [hB₁] at hExt ⊢
    let r1 := lazyRoRun r256_pos k (roHashPair defVal defVal) tab ω
    obtain ⟨k₂, ω₂, _, hB₂⟩ := lazyRoRun_bind_eq r256_pos k₁
      (roSparseTree.hashParents defVal overrides parents)
      (fun nextOv => roSparseTree d r1.2 nextOv) r1.1 ω₁
    rw [hB₂] at hExt ⊢
    let r2 := lazyRoRun r256_pos k₁ (roSparseTree.hashParents defVal overrides parents) r1.1 ω₁
    have hExt1 : ∀ (x : Dg × Dg) (z : Fin R256), roLookup x r1.1 = some z → roLookup x tabFinal = some z :=
      fun x z hL => hExt x z
        (lazyRoRun_preserves_lookup r256_pos k₂ _ r2.1 ω₂
          (lazyRoRun_preserves_lookup r256_pos k₁ _ r1.1 ω₁ hL))
    have hExt2 : ∀ (x : Dg × Dg) (z : Fin R256), roLookup x r2.1 = some z → roLookup x tabFinal = some z :=
      fun x z hL => hExt x z (lazyRoRun_preserves_lookup r256_pos k₂ _ r2.1 ω₂ hL)
    obtain ⟨hDefEq, hDefQ⟩ := roHashPair_sound hExt1
    obtain ⟨hParEq, hParQ⟩ := roSparseTree_hashParents_sound defVal overrides parents k₁ r1.1 ω₁ tabFinal hExt2
    obtain ⟨hSubRoot, hSubIn⟩ := roSparseTree_sound d r1.2 r2.2 k₂ r2.1 ω₂ tabFinal hExt
    let H := compOfRoTable tabFinal
    let Q := askedOfRoTable tabFinal
    -- Pointwise equality `evalSparse r1.2 r2.2 = PanZk.Zkvm.SolanaSquared.Book.up H (evalSparse defVal overrides)`:
    have hUpEq : evalSparse r1.2 r2.2 = PanZk.Zkvm.SolanaSquared.Book.up H (evalSparse defVal overrides) := by
      funext i
      dsimp only [r1, r2] at hDefEq hParEq
      rw [hDefEq, hParEq]
      unfold evalSparse PanZk.Zkvm.SolanaSquared.Book.up
      rw [find_map_pair_eq _ (fun p : Nat => p) i parents]
      dsimp only
      cases hFind : parents.find? (fun p => p == i) with
      | some p =>
        have hpTest := List.find?_some hFind
        have hpEq : p = i := eq_of_beq hpTest
        subst hpEq
        rfl
      | none =>
        have hNo2i : overrides.find? (fun p => p.1 == 2 * i) = none := by
          apply List.find?_eq_none.mpr
          intro p hp hBeq
          have hpEq : p.1 = 2 * i := eq_of_beq hBeq
          have hDiv : p.1 / 2 = i := by omega
          have hInPar : i ∈ parents :=
            (mem_dedupNats_iff i _).mpr (List.mem_map.mpr ⟨p, hp, hDiv⟩)
          exact List.find?_eq_none.mp hFind i hInPar (beq_self_eq_true i)
        have hNo2i1 : overrides.find? (fun p => p.1 == 2 * i + 1) = none := by
          apply List.find?_eq_none.mpr
          intro p hp hBeq
          have hpEq : p.1 = 2 * i + 1 := eq_of_beq hBeq
          have hDiv : p.1 / 2 = i := by omega
          have hInPar : i ∈ parents :=
            (mem_dedupNats_iff i _).mpr (List.mem_map.mpr ⟨p, hp, hDiv⟩)
          exact List.find?_eq_none.mp hFind i hInPar (beq_self_eq_true i)
        rw [hNo2i, hNo2i1]
        rfl
    have hLevelQ : ∀ i, i < 2 ^ d →
        Q (evalSparse defVal overrides (2 * i)) (evalSparse defVal overrides (2 * i + 1)) := by
      intro i _
      by_cases hIn : i ∈ parents
      · exact hParQ i hIn
      · have hNo2i : overrides.find? (fun p => p.1 == 2 * i) = none := by
          apply List.find?_eq_none.mpr
          intro p hp hBeq
          have hpEq : p.1 = 2 * i := eq_of_beq hBeq
          exact hIn ((mem_dedupNats_iff i _).mpr (List.mem_map.mpr ⟨p, hp, by omega⟩))
        have hNo2i1 : overrides.find? (fun p => p.1 == 2 * i + 1) = none := by
          apply List.find?_eq_none.mpr
          intro p hp hBeq
          have hpEq : p.1 = 2 * i + 1 := eq_of_beq hBeq
          exact hIn ((mem_dedupNats_iff i _).mpr (List.mem_map.mpr ⟨p, hp, by omega⟩))
        unfold evalSparse
        rw [hNo2i, hNo2i1]
        exact hDefQ
    rw [hUpEq] at hSubRoot hSubIn
    exact ⟨hSubRoot, hLevelQ, hSubIn⟩

/-- Construct a deterministic distinct-positive-digest coin tape `Fin (powCoins R256 k)` drawing
`1, 2, ..., k` (`< 2 ^ 256` whenever `k + 1 < 2 ^ 256`), guaranteeing `roZeroHit = false` and
`roCollision = false` on any `lazyRoRun` execution! -/
def ascendingRoTape : (k : Nat) → (start : Nat) → (hFit : start + k < R256) → Fin (powCoins R256 k)
  | 0, _, _ => ⟨0, Nat.zero_lt_one⟩
  | k + 1, s, hFit =>
    finProdJoin ⟨s, by omega⟩ (ascendingRoTape k (s + 1) (by omega))

private theorem roHasVal_false_of_lt {Q : Type} {R : Nat} {s : Nat} (hs : s < R) :
    ∀ (tab : RoTable Q R),
      (∀ p ∈ tab, p.2.val < s) →
      roHasVal ⟨s, hs⟩ tab = false
  | [], _ => rfl
  | (k, v) :: tl, hLt => by
    unfold roHasVal
    have hv : v.val < s := hLt (k, v) (.head _)
    have hne : (v == (⟨s, hs⟩ : Fin R)) = false :=
      beq_eq_false_iff_ne.mpr (fun e => Nat.ne_of_lt hv (congrArg Fin.val e))
    rw [hne, Bool.false_or]
    exact roHasVal_false_of_lt hs tl (fun p hp => hLt p (.tail _ hp))

private theorem roCollision_cons_of_not_hasVal {Q : Type} [DecidableEq Q] {R : Nat}
    {x : Q} {r : Fin R} {tab : RoTable Q R}
    (hColl : roCollision tab = false) (hHas : roHasVal r tab = false) :
    roCollision ((x, r) :: tab) = false := by
  unfold roCollision
  rw [hColl, Bool.or_false]
  apply Bool.eq_false_iff.mpr
  intro hAny
  obtain ⟨p, hp, hDec⟩ := List.any_eq_true.mp hAny
  obtain ⟨_, heq⟩ := of_decide_eq_true hDec
  have hMemHas : ∀ (t : RoTable Q R), p ∈ t → roHasVal p.2 t = true := by
    intro t
    induction t with
    | nil => intro hm; nomatch hm
    | cons _ tl ih =>
      intro hm
      unfold roHasVal
      rcases List.mem_cons.mp hm with rfl | htl
      · simp
      · simp [ih htl]
  have hIn := hMemHas tab hp
  rw [heq, hHas] at hIn
  cases hIn

private theorem ascendingRoTape_no_broken {α : Type} :
    ∀ (k : Nat) (s : Nat) (hPosS : 0 < s) (hFit : s + k < R256)
      {b : Budget (roSpec (Dg × Dg) R256)}
      (c : OracleComp (roSpec (Dg × Dg) R256) α)
      (hw : WithinBudget b c) (hk : b.perDom () ≤ k)
      (tab : RoTable (Dg × Dg) R256),
      (∀ p ∈ tab, 0 < p.2.val ∧ p.2.val < s) →
      roCollision tab = false →
      let tabOut := (lazyRoRun r256_pos k c tab (ascendingRoTape k s hFit)).1
      roZeroHit tabOut = false ∧ roCollision tabOut = false
  | _, _, _, _, _, .pure _, _, _, tab, hBounds, hColl => by
    simp only [lazyRoRun]
    refine ⟨?_, hColl⟩
    apply Bool.eq_false_iff.mpr
    intro hZ
    obtain ⟨p, hp, hEq0⟩ := List.any_eq_true.mp hZ
    have h0 : p.2.val = 0 := eq_of_beq hEq0
    have := (hBounds p hp).1
    omega
  | 0, _, _, _, _, .query () _ _, .query _ _ _ _ hDom _, hk, _, _, _ => by
    omega
  | k + 1, s, hPosS, hFit, b, .query () x cont, .query _ _ _ _ _ hCont, hk, tab, hBounds, hColl => by
    have hk' : (b.consume ()).perDom () ≤ k := by unfold Budget.consume; simp <;> omega
    simp only [lazyRoRun, ascendingRoTape, finProdSplit_join]
    cases hL : roLookup x tab with
    | some y =>
      exact ascendingRoTape_no_broken k (s + 1) (by omega) (by omega) (cont y) (hCont y) hk' tab
        (fun p hp => ⟨(hBounds p hp).1, Nat.lt_succ_of_lt (hBounds p hp).2⟩) hColl
    | none =>
      have hsLt : s < R256 := by omega
      have hHas : roHasVal ⟨s, hsLt⟩ tab = false :=
        roHasVal_false_of_lt hsLt tab (fun p hp => (hBounds p hp).2)
      have hColl' := roCollision_cons_of_not_hasVal (x := x) hColl hHas
      refine ascendingRoTape_no_broken k (s + 1) (by omega) (by omega)
        (cont ⟨s, hsLt⟩) (hCont ⟨s, hsLt⟩) hk' ((x, ⟨s, hsLt⟩) :: tab) ?_ hColl'
      intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact ⟨hPosS, Nat.lt_succ_self s⟩
      · exact ⟨(hBounds p htl).1, Nat.lt_succ_of_lt (hBounds p htl).2⟩

private theorem withinBudget_roHashPair (a b : Dg) :
    WithinBudget (⟨fun _ => 1, 1⟩ : Budget (roSpec (Dg × Dg) R256)) (roHashPair a b) :=
  WithinBudget.query (spec := roSpec (Dg × Dg) R256) (b := ⟨fun _ => 1, 1⟩) () (a,b)
    (fun y => .pure (dgOfFin256 y)) Nat.zero_lt_one Nat.zero_lt_one (fun y => .pure _ (dgOfFin256 y))

private theorem withinBudget_roChainFrom :
    (xs : List Dg) → (acc : Dg) →
    WithinBudget (⟨fun _ => xs.length, xs.length⟩ : Budget (roSpec (Dg × Dg) R256)) (roChainFrom acc xs)
  | [], acc => .pure _ acc
  | y :: ys, acc => by
    have h1 := withinBudget_bind (withinBudget_roHashPair acc y)
      (fun h => withinBudget_roChainFrom ys h)
    refine withinBudget_mono h1 ⟨fun _ => ?_, ?_⟩ <;>
      (unfold Budget.add; simp only [List.length_cons]; omega)

private theorem length_dedupNats_le : (l : List Nat) → (dedupNats l).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    unfold dedupNats
    have ih := length_dedupNats_le xs
    cases memBool x xs <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem withinBudget_hashParents (defVal : Dg) (overrides : List (Nat × Dg)) :
    (ps : List Nat) →
    WithinBudget (⟨fun _ => ps.length, ps.length⟩ : Budget (roSpec (Dg × Dg) R256))
      (roSparseTree.hashParents defVal overrides ps)
  | [] => .pure _ []
  | p :: ps => by
    have hPair := withinBudget_roHashPair
      (evalSparse defVal overrides (2 * p)) (evalSparse defVal overrides (2 * p + 1))
    have hStep := withinBudget_bind hPair (fun h =>
      withinBudget_bind (withinBudget_hashParents defVal overrides ps)
        (fun rest => WithinBudget.pure (⟨fun _ => 0, 0⟩ : Budget (roSpec (Dg × Dg) R256)) ((p, h) :: rest)))
    refine withinBudget_mono hStep ⟨fun _ => ?_, ?_⟩ <;>
      (unfold Budget.add; simp only [List.length_cons]; omega)

/-- Fixed-cap sparse tree builder carrying an explicit list length cap `m` (`overrides.length ≤ m`)
so its `OracleComp` syntax tree has uniform finite budget `d * (1 + m)` across all oracle responses. -/
def roSparseTreeCapped (m : Nat) : Nat → Dg → List (Nat × Dg) → OracleComp (roSpec (Dg × Dg) R256) Dg
  | 0, defVal, overrides => return evalSparse defVal overrides 0
  | d + 1, defVal, overrides => do
    let defNext ← roHashPair defVal defVal
    let parents := (dedupNats (overrides.map (fun p => p.1 / 2))).take m
    let nextOverrides ← roSparseTree.hashParents defVal overrides parents
    roSparseTreeCapped m d defNext (nextOverrides.take m)

private theorem take_eq_self_of_le {α : Type} :
    ∀ (l : List α) (m : Nat), l.length ≤ m → l.take m = l
  | [], _, _ => by simp
  | _ :: _, 0, h => by simp at h
  | x :: xs, m + 1, h => congrArg (x :: ·) (take_eq_self_of_le xs m (by simpa using h))

private theorem hashParents_len_eq (defVal : Dg) (overrides : List (Nat × Dg)) :
    ∀ (ps : List Nat) (k : Nat) (tab : RoTable (Dg × Dg) R256) (ω : Fin (powCoins R256 k)),
      (lazyRoRun r256_pos k (roSparseTree.hashParents defVal overrides ps) tab ω).2.length = ps.length := by
  intro ps k tab ω
  have hSnd := (roSparseTree_hashParents_sound defVal overrides ps k tab ω
    (lazyRoRun r256_pos k (roSparseTree.hashParents defVal overrides ps) tab ω).1
    (fun _ _ h => h)).1
  rw [hSnd, List.length_map]

private theorem roSparseTreeCapped_eq_uncapped (m : Nat) :
    ∀ (d : Nat) (defVal : Dg) (overrides : List (Nat × Dg)) (k : Nat)
      (tab : RoTable (Dg × Dg) R256) (ω : Fin (powCoins R256 k)),
      overrides.length ≤ m →
      lazyRoRun r256_pos k (roSparseTreeCapped m d defVal overrides) tab ω =
        lazyRoRun r256_pos k (roSparseTree d defVal overrides) tab ω
  | 0, _, _, _, _, _, _ => rfl
  | d + 1, defVal, overrides, k, tab, ω, hLe => by
    dsimp only [roSparseTreeCapped, roSparseTree, Bind.bind, OracleComp.instMonad]
    let parents := dedupNats (overrides.map (fun p => p.1 / 2))
    have hParLe : parents.length ≤ m :=
      Nat.le_trans (length_dedupNats_le _) (by rw [List.length_map]; exact hLe)
    rw [take_eq_self_of_le parents m hParLe]
    have hSplit1 : ∀ (f₁ f₂ : Dg → OracleComp (roSpec (Dg × Dg) R256) Dg),
        (∀ (kA : Nat) (tabA : RoTable (Dg × Dg) R256) (ωA : Fin (powCoins R256 kA)) (v : Dg),
          lazyRoRun r256_pos kA (f₁ v) tabA ωA = lazyRoRun r256_pos kA (f₂ v) tabA ωA) →
        lazyRoRun r256_pos k ((roHashPair defVal defVal).bind f₁) tab ω =
        lazyRoRun r256_pos k ((roHashPair defVal defVal).bind f₂) tab ω := by
      intro f₁ f₂ hEqF
      dsimp only [roHashPair, Bind.bind, Pure.pure, OracleComp.instMonad, OracleComp.queryOne,
        OracleComp.bind]
      cases k with
      | zero =>
        cases hL : roLookup (defVal, defVal) tab <;>
          simpa only [lazyRoRun, hL] using hEqF _ _ _ _
      | succ k' =>
        cases hL : roLookup (defVal, defVal) tab <;>
          simpa only [lazyRoRun, hL] using hEqF _ _ _ _
    apply hSplit1
    intro kA tabA ωA defNext
    have hSplit2 : ∀ (cP : OracleComp (roSpec (Dg × Dg) R256) (List (Nat × Dg)))
        (kP : Nat) (tabP : RoTable (Dg × Dg) R256) (ωP : Fin (powCoins R256 kP)),
        (lazyRoRun r256_pos kP cP tabP ωP).2.length ≤ m →
        lazyRoRun r256_pos kP (cP.bind fun nextOv => roSparseTreeCapped m d defNext (nextOv.take m)) tabP ωP =
        lazyRoRun r256_pos kP (cP.bind fun nextOv => roSparseTree d defNext nextOv) tabP ωP := by
      intro cP
      induction cP with
      | pure out =>
        intro kP tabP ωP hOutLe
        simp only [OracleComp.bind, lazyRoRun] at hOutLe ⊢
        rw [take_eq_self_of_le out m hOutLe]
        exact roSparseTreeCapped_eq_uncapped m d defNext out kP tabP ωP hOutLe
      | query u x cont ih =>
        cases u
        intro kP tabP ωP hOutLe
        cases kP with
        | zero =>
          simp only [OracleComp.bind, lazyRoRun] at hOutLe ⊢
          cases hL : roLookup x tabP with
          | some y => rw [hL] at hOutLe; exact ih y 0 tabP ωP hOutLe
          | none   => rw [hL] at hOutLe; exact ih ⟨0, r256_pos⟩ 0 ((x, ⟨0, r256_pos⟩) :: tabP) ωP hOutLe
        | succ kP' =>
          simp only [OracleComp.bind, lazyRoRun] at hOutLe ⊢
          cases hL : roLookup x tabP with
          | some y => rw [hL] at hOutLe; exact ih y kP' tabP (finProdSplit ωP).2 hOutLe
          | none   => rw [hL] at hOutLe; exact ih (finProdSplit ωP).1 kP' ((x, (finProdSplit ωP).1) :: tabP) (finProdSplit ωP).2 hOutLe
    apply hSplit2
    rw [hashParents_len_eq]
    exact hParLe

private theorem withinBudget_roSparseTreeCapped (m : Nat) :
    ∀ (d : Nat) (defVal : Dg) (overrides : List (Nat × Dg)),
      WithinBudget (⟨fun _ => d * (1 + m), d * (1 + m)⟩ : Budget (roSpec (Dg × Dg) R256))
        (roSparseTreeCapped m d defVal overrides)
  | 0, defVal, overrides => .pure _ (evalSparse defVal overrides 0)
  | d + 1, defVal, overrides => by
    let parents := (dedupNats (overrides.map (fun p => p.1 / 2))).take m
    have hParLen : parents.length ≤ m := List.length_take_le m _
    have hStep := withinBudget_bind (withinBudget_roHashPair defVal defVal) (fun defNext =>
      withinBudget_bind
        (withinBudget_mono (b₂ := ⟨fun _ => m, m⟩) (withinBudget_hashParents defVal overrides parents)
          ⟨fun _ => hParLen, hParLen⟩)
        (fun nextOv => withinBudget_roSparseTreeCapped m d defNext (nextOv.take m)))
    refine withinBudget_mono hStep ⟨fun _ => ?_, ?_⟩ <;>
      (unfold Budget.add; dsimp only; rw [Nat.succ_mul]; omega)

/-! ### Concrete 4-Seat (`f = 1`, Quorum `3`) Capstone World Objects -/

/-- 4-seat committee (`f = 1`, quorum `3`, `4 + 1 < 2 * 3`) signature scheme over `AnchorVote`. -/
def capstoneSigScheme : SigScheme 2 Bool Bool AnchorVote Bool where
  kPos   := by decide
  keygen := fun k => (k.val == 1, k.val == 1)
  sign   := fun sk m => xor sk (m.inputsRoot.a.getLsbD 0)
  verify := fun pk m sig => sig == xor pk (m.inputsRoot.a.getLsbD 0)

/-- Seat `3` is corrupt (`corruptCount = 1 ≤ 1`): it signs any vote it is asked, two at one place when
asked. Seats `0, 1, 2` run `HonestCoresC.decideSignsOnce`. -/
def capstoneIsCorrupt : Fin 4 → Bool := fun v => v.val == 3

/-- Symmetric threshold KEM (`k_thresh = 3`) over `Bool` keys (`Char2Group`). -/
def capstoneSymmetricKem : SymmetricKem 2 2 2 Bool Bool Bool Bool where
  kPos          := by decide
  ePos          := by decide
  sPos          := by decide
  keygen        := fun k => (k.val == 1, k.val == 1)
  encap         := fun ek e => (xor ek (e.val == 1), e.val == 1)
  randKey       := fun r => r.val == 1
  decap         := fun dk ct => xor dk ct
  keyGroup      := {
    zero      := false
    add       := xor
    add_assoc := Bool.xor_assoc
    add_comm  := Bool.xor_comm
    zero_add  := Bool.false_xor
    add_zero  := Bool.xor_false
    add_self  := Bool.xor_self
  }
  randKeyInv    := fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  randKey_left  := fun ⟨v, hv⟩ => by
    apply Fin.ext
    match v with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => omega
  randKey_right := fun b => by cases b <;> rfl

/-- Unit `SvmHost` handler for deterministic host execution. -/
def capstoneHostHandler : StatefulHandler (svmHostSpec Nat Bool) Unit where
  coins    := 1
  coinsPos := Nat.zero_lt_one
  init     := fun _ => ()
  handle   := fun _ () q => ((), decide (q % 2 = 0))

/-- Combined `(KemRelease ⊕ₒ SvmHost)` handler for 4-seat `safety_and_finality`. -/
def capstoneKemHostHandler :
    StatefulHandler (multiKemSpec 2 2 Bool Bool Bool ⊕ₒ svmHostSpec Nat Bool) (Unit × Unit) :=
  StatefulHandler.sum (haltedKemHandler 2 2 Bool Bool Bool) capstoneHostHandler

/-- Combined `(Sign ⊕ₒ SvmHost)` handler for `gradual_release_privacy`. -/
def capstoneSignHostHandler :
    StatefulHandler (multiSignSpec 4 AnchorVote Bool ⊕ₒ svmHostSpec Nat Bool)
      (((Fin 4 → Bool) × (Fin 4 → List (SeatPlace × AnchorVote))) × Unit) :=
  StatefulHandler.sum (multiSignsOnceHandler capstoneSigScheme capstoneIsCorrupt) capstoneHostHandler

def capstoneVaultAddr : Dg := ⟨99#64, 0#64, 0#64, 0#64⟩
def capstoneWalletBookKey : Dg := ⟨77#64, 0#64, 0#64, 0#64⟩
def capstonePoolBookKey : Dg := ⟨88#64, 0#64, 0#64, 0#64⟩
def capstoneRecipient : Dg := ⟨55#64, 0#64, 0#64, 0#64⟩
def capstoneWalSlot1 : Dg := ⟨1#64, 0#64, 0#64, 0#64⟩
def capstonePoolSlot2 : Dg := ⟨2#64, 0#64, 0#64, 0#64⟩
def capstoneNatSlot3 : Dg := ⟨3#64, 0#64, 0#64, 0#64⟩
def capstoneNf0 : Dg := ⟨101#64, 0#64, 0#64, 0#64⟩
def capstoneNf1 : Dg := ⟨102#64, 0#64, 0#64, 0#64⟩

/-- Instance digest `inst` inhabited by `RunsHere id capstoneInst (0#64, 0#64, 0#64)`. -/
def capstoneId50 : D50 := ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
def capstoneInst : Dg :=
  headDg (twoBlocks id (instanceBlocks (headD50 (twoBlocks id (solanaBlocks capstoneId50 capstoneId50)))
    (List.replicate 6 0#64)))

theorem capstone_runsHere : RunsHere id capstoneInst (0#64, 0#64, 0#64) :=
  ⟨capstoneId50, capstoneId50, List.replicate 6 0#64, rfl, by decide, by decide, rfl, rfl⟩

/-- Monotone postcondition combinator for sequential `OracleComp (roSpec (Dg × Dg) R256)` builders. -/
def RoEnsures {α : Type} (c : OracleComp (roSpec (Dg × Dg) R256) α)
    (post : Comp → Asked → α → Prop) : Prop :=
  ∀ (k : Nat) (tab : RoTable (Dg × Dg) R256) (ω : Fin (powCoins R256 k))
    (tabFinal : RoTable (Dg × Dg) R256),
    (∀ (x : Dg × Dg) (y : Fin R256),
      roLookup x (lazyRoRun r256_pos k c tab ω).1 = some y →
      roLookup x tabFinal = some y) →
    post (compOfRoTable tabFinal) (askedOfRoTable tabFinal) (lazyRoRun r256_pos k c tab ω).2

private theorem roEnsures_pure {α : Type} (a : α) :
    RoEnsures (pure a) (fun _ _ out => out = a) :=
  fun _ _ _ _ _ => rfl

private theorem roEnsures_chain (xs : List Dg) :
    RoEnsures (roChain xs) (fun H Q out => out = chain H xs ∧ ChainIn H Q Dg.zero xs) :=
  fun k tab ω tabFinal hExt => roChainFrom_sound xs Dg.zero k tab ω tabFinal hExt

private theorem roEnsures_sparseTreeCapped (m d : Nat) (defVal : Dg)
    (overrides : List (Nat × Dg)) (hLe : overrides.length ≤ m) :
    RoEnsures (roSparseTreeCapped m d defVal overrides)
      (fun H Q out => out = treeRoot H d (evalSparse defVal overrides) ∧
                      TreeIn H Q d (evalSparse defVal overrides)) := by
  intro k tab ω tabFinal hExt
  rw [roSparseTreeCapped_eq_uncapped m d defVal overrides k tab ω hLe] at hExt ⊢
  exact roSparseTree_sound d defVal overrides k tab ω tabFinal hExt

private theorem roEnsures_bind {α β : Type}
    {c : OracleComp (roSpec (Dg × Dg) R256) α} {post₁ : Comp → Asked → α → Prop}
    {f : α → OracleComp (roSpec (Dg × Dg) R256) β} {post₂ : α → Comp → Asked → β → Prop}
    (hc : RoEnsures c post₁) (hf : ∀ a, RoEnsures (f a) (post₂ a)) :
    RoEnsures (c >>= f) (fun H Q b => ∃ a, post₁ H Q a ∧ post₂ a H Q b) := by
  intro k tab ω tabFinal hExt
  dsimp only [Bind.bind, OracleComp.instMonad] at hExt ⊢
  obtain ⟨k', ω', _, hB⟩ := lazyRoRun_bind_eq r256_pos k c f tab ω
  rw [hB] at hExt ⊢
  let r1 := lazyRoRun r256_pos k c tab ω
  have hExt1 : ∀ (x : Dg × Dg) (y : Fin R256), roLookup x r1.1 = some y → roLookup x tabFinal = some y :=
    fun x y hL => hExt x y (lazyRoRun_preserves_lookup r256_pos k' (f r1.2) r1.1 ω' hL)
  exact ⟨r1.2, hc k tab ω tabFinal hExt1, hf r1.2 k' r1.1 ω' tabFinal hExt⟩

private theorem withinBudget_roChain_len (xs : List Dg) (n : Nat) (hn : xs.length = n) :
    WithinBudget (⟨fun _ => n, n⟩ : Budget (roSpec (Dg × Dg) R256)) (roChain xs) := by
  subst hn
  exact withinBudget_roChainFrom xs Dg.zero

private theorem withinBudget_bindM {spec : OracleSpec} {α β : Type} [DecidableEq spec.ι]
    {b₁ b₂ : Budget spec} {c : OracleComp spec α} {k : α → OracleComp spec β}
    (hc : WithinBudget b₁ c) (hk : ∀ a, WithinBudget b₂ (k a)) :
    WithinBudget (b₁.add b₂) (c >>= k) :=
  withinBudget_bind hc hk

/-! The example ledgers have at most three addresses. At each level at most one
digit contains two or more of them. Its index is either the common digit of
the first two or the third digit. This gives a fixed query bound even when
several leading digits agree. A branch with no shared digit discards the
extra result. The construction works for every tape, including zero replies. -/

open PanZk.Zkvm.SolanaSquared.Book (digit placeOf dgOf mapRoot level cell CellIn Two Sole
  forms cell_none cell_sole cell_two not_sole WholeIn accLeaf_vals Val)

private def AtThree (a b c : Nat) (f : Nat → Dg) : Prop :=
  ∀ i, f i ≠ Dg.zero → i = a ∨ i = b ∨ i = c

private def pickThree (a b c : Nat) (f : Nat → Dg) : Nat :=
  if f a ≠ Dg.zero then a else if f b ≠ Dg.zero then b else c

private def leafThree (a b c : Nat) (f : Nat → Dg) (nested : Dg) : Dg :=
  let i := pickThree a b c f
  if (f a = Dg.zero ∨ a = i) ∧ (f b = Dg.zero ∨ b = i) ∧ (f c = Dg.zero ∨ c = i)
  then f i else nested

private theorem leafThree_eq {H : Comp} {n q a b c : Nat} {f : Nat → Dg} {v : Dg}
    (hf : AtThree a b c f) (hv : Two f → v = cell H n q f) :
    leafThree a b c f v = cell H n q f := by
  unfold leafThree
  dsimp only
  rcases forms f with h | ⟨i, hi⟩ | h
  · rw [cell_none h]
    simp [h]
  · have hp : pickThree a b c f = i := by
      unfold pickThree
      split
      · exact hi.2 _ ‹_›
      · rename_i ha
        split
        · exact hi.2 _ ‹_›
        · rename_i hb
          rcases hf i hi.1 with rfl | rfl | e
          · exact absurd hi.1 ha
          · exact absurd hi.1 hb
          · exact e.symm
    have atOne (j : Nat) : f j = Dg.zero ∨ j = i :=
      by
        by_cases h : f j = Dg.zero
        · exact Or.inl h
        · exact Or.inr (hi.2 j h)
    rw [hp, if_pos ⟨atOne a, atOne b, atOne c⟩, cell_sole hi]
  · split
    · rename_i one
      have eq (j : Nat) (hj : f j ≠ Dg.zero) : j = pickThree a b c f := by
        rcases hf j hj with rfl | rfl | rfl
        · exact one.1.resolve_left hj
        · exact one.2.1.resolve_left hj
        · exact one.2.2.resolve_left hj
      obtain ⟨i,j,ne,hi,hj⟩ := h
      exact absurd ((eq i hi).trans (eq j hj).symm) ne
    · exact hv h

private def cutThree (p : Nat → Nat) (q d : Nat) (f : Nat → Dg) (i : Nat) : Dg :=
  if digit q (p i) = d then f i else Dg.zero

private def sharedThree (a b c : Nat) (p : Nat → Nat) (q : Nat) : Nat :=
  if digit q (p a) = digit q (p b) then digit q (p a) else digit q (p c)

private def rowsThree (a b c : Nat) (p : Nat → Nat) (q : Nat) (f : Nat → Dg) (v : Dg) :=
  let item (i : Nat) :=
    let d := digit q (p i)
    (d, leafThree a b c (cutThree p q d f) v)
  [item a, item b, item c]

private theorem cutThree_ne {p : Nat → Nat} {q d i : Nat} {f : Nat → Dg}
    (h : cutThree p q d f i ≠ Dg.zero) : digit q (p i) = d ∧ f i ≠ Dg.zero := by
  unfold cutThree at h
  split at h
  · exact ⟨‹_›, h⟩
  · exact absurd rfl h

private theorem cutThree_support {a b c : Nat} {f : Nat → Dg} (hf : AtThree a b c f)
    (p : Nat → Nat) (q d : Nat) : AtThree a b c (cutThree p q d f) :=
  fun i hi => hf i (cutThree_ne hi).2

private theorem cutThree_shared {a b c q d : Nat} {p : Nat → Nat} {f : Nat → Dg}
    (hf : AtThree a b c f) (h : Two (cutThree p q d f)) : d = sharedThree a b c p q := by
  obtain ⟨i,j,hij,hi,hj⟩ := h
  obtain ⟨ei,hi⟩ := cutThree_ne hi
  obtain ⟨ej,hj⟩ := cutThree_ne hj
  unfold sharedThree
  rcases hf i hi with rfl | rfl | rfl <;> rcases hf j hj with rfl | rfl | rfl <;>
    split <;> grind

private theorem cutThree_eq {H : Comp} {p : Nat → Nat} {f : Nat → Dg}
    (hp : ∀ i, f i ≠ Dg.zero → p i = placeOf H i) (q d : Nat) :
    cutThree p q d f = PanZk.Zkvm.SolanaSquared.Book.only H q d f := by
  funext i
  by_cases h : f i = Dg.zero
  · simp [cutThree, PanZk.Zkvm.SolanaSquared.Book.only, h]
  · simp only [cutThree, PanZk.Zkvm.SolanaSquared.Book.only, hp i h]

private theorem rowsThree_eq {H : Comp} {p : Nat → Nat} {a b c n q : Nat} {f : Nat → Dg} {v : Dg}
    (hf : AtThree a b c f) (hp : ∀ i, f i ≠ Dg.zero → p i = placeOf H i)
    (hv : ∀ d, Two (cutThree p q d f) → v = cell H n (q+1) (cutThree p q d f)) :
    evalSparse Dg.zero (rowsThree a b c p q f v) =
      fun d => cell H n (q+1) (PanZk.Zkvm.SolanaSquared.Book.only H q d f) := by
  funext d
  rw [← cutThree_eq hp]
  have he := leafThree_eq (cutThree_support hf p q d) (hv d)
  unfold evalSparse rowsThree
  by_cases ha : digit q (p a) = d
  · simpa [ha] using he
  by_cases hb : digit q (p b) = d
  · simpa [ha, hb] using he
  by_cases hc : digit q (p c) = d
  · simpa [ha, hb, hc] using he
  have none : ∀ i, cutThree p q d f i = Dg.zero := by
    intro i
    apply Classical.byContradiction
    intro h
    obtain ⟨e,t⟩ := cutThree_ne h
    rcases hf i t with rfl | rfl | rfl <;> contradiction
  rw [cell_none none]
  simp [ha, hb, hc]

private def roLevelThree (a b c : Nat) (p : Nat → Nat) : Nat → Nat → (Nat → Dg) →
    OracleComp (roSpec (Dg × Dg) R256) Dg
  | 0, q, f => roSparseTreeCapped 3 32 Dg.zero (rowsThree a b c p q f Dg.zero)
  | n+1, q, f => do
    let child ← roLevelThree a b c p n (q+1) (cutThree p q (sharedThree a b c p q) f)
    let v ← roChain [child]
    roSparseTreeCapped 3 32 Dg.zero (rowsThree a b c p q f v)

private def LevelThreeIn (H : Comp) (Q : Asked) (n q : Nat) (f : Nat → Dg) : Prop :=
  TreeIn H Q 32 (fun d => cell H n (q+1) (PanZk.Zkvm.SolanaSquared.Book.only H q d f)) ∧
  ∀ d, CellIn H Q n (q+1) (PanZk.Zkvm.SolanaSquared.Book.only H q d f)

private theorem roLevelThree_sound (a b c : Nat) (p : Nat → Nat) (n q : Nat) (f : Nat → Dg)
    (hf : AtThree a b c f) :
    RoEnsures (roLevelThree a b c p n q f) (fun H Q r =>
      (∀ i, f i ≠ Dg.zero → p i = placeOf H i) → r = level H n q f ∧ LevelThreeIn H Q n q f) := by
  induction n generalizing q f with
  | zero =>
    rw [roLevelThree]
    intro k t ω tf ext hp
    obtain ⟨e,h⟩ := roEnsures_sparseTreeCapped 3 32 Dg.zero (rowsThree a b c p q f Dg.zero)
      (by simp [rowsThree]) k t ω tf ext
    have he := rowsThree_eq (n := 0) (q := q) (v := Dg.zero) hf hp (fun d two => by
      unfold cell
      rw [dif_neg (not_sole two), if_pos two])
    rw [he] at e h
    exact ⟨e,h,fun _ => trivial⟩
  | succ n ih =>
    rw [roLevelThree]
    intro k t ω tf ext hp
    let s := sharedThree a b c p q
    have chainProof := roEnsures_bind (ih (q+1) _ (cutThree_support hf p q s)) fun child =>
      roEnsures_bind (roEnsures_chain [child]) fun v =>
      roEnsures_sparseTreeCapped 3 32 Dg.zero (rowsThree a b c p q f v) (by simp [rowsThree])
    obtain ⟨child,hchild,v,⟨ev,hv⟩,e,h⟩ := chainProof k t ω tf ext
    obtain ⟨ec,ht,hs⟩ := hchild (fun i hi => hp i (cutThree_ne hi).2)
    have he := rowsThree_eq (n := n+1) (q := q) (v := v) hf hp (fun d two => by
      have ed : d = s := cutThree_shared hf two
      rw [cell_two two, ed, ← ec]
      exact ev)
    rw [he] at e h
    refine ⟨e,h,fun d => ?_⟩
    rw [← cutThree_eq hp, CellIn]
    intro two
    have ed : d = s := cutThree_shared hf two
    rw [ed]
    exact ⟨by rw [← ec]; exact hv.1, ht, hs⟩

private def roMapThree (a b c : Nat) (f : Nat → Dg) : OracleComp (roSpec (Dg × Dg) R256) Dg := do
  let pa ← roChain [dgOf a]
  let pb ← roChain [dgOf b]
  let pc ← roChain [dgOf c]
  roLevelThree a b c (fun i => if i = a then pa.nat else if i = b then pb.nat else pc.nat) 7 0 f

private theorem roMapThree_sound (a b c : Nat) (f : Nat → Dg) (hf : AtThree a b c f) :
    RoEnsures (roMapThree a b c f) (fun H Q r => r = mapRoot H f ∧ LevelThreeIn H Q 7 0 f) := by
  intro k t ω tf ext
  have ch := roEnsures_bind (roEnsures_chain [dgOf a]) fun pa =>
    roEnsures_bind (roEnsures_chain [dgOf b]) fun pb =>
    roEnsures_bind (roEnsures_chain [dgOf c]) fun pc =>
    roLevelThree_sound a b c (fun i => if i = a then pa.nat else if i = b then pb.nat else pc.nat) 7 0 f hf
  obtain ⟨pa,⟨ea,_⟩,pb,⟨eb,_⟩,pc,⟨ec,_⟩,r⟩ := ch k t ω tf ext
  apply r
  intro i hi
  rw [ea, eb, ec]
  split
  · subst i; rfl
  · rename_i ha
    split
    · subst i; rfl
    · rename_i hb
      have e := ((hf i hi).resolve_left ha).resolve_left hb
      subst i; rfl

private theorem withinBudget_roLevelThree (a b c : Nat) (p : Nat → Nat) (n q : Nat) (f : Nat → Dg) :
    WithinBudget (⟨fun _ => 128 + 129*n, 128 + 129*n⟩ : Budget (roSpec (Dg × Dg) R256))
      (roLevelThree a b c p n q f) := by
  induction n generalizing q f with
  | zero => exact withinBudget_roSparseTreeCapped 3 32 Dg.zero _
  | succ n ih =>
    rw [roLevelThree]
    have h := withinBudget_bindM (ih (q+1) (cutThree p q (sharedThree a b c p q) f)) fun child =>
      withinBudget_bindM (withinBudget_roChain_len [child] 1 rfl) fun v =>
      withinBudget_roSparseTreeCapped 3 32 Dg.zero (rowsThree a b c p q f v)
    refine withinBudget_mono h ⟨fun _ => ?_, ?_⟩ <;> (unfold Budget.add; dsimp only; omega)

private theorem withinBudget_roMapThree (a b c : Nat) (f : Nat → Dg) :
    WithinBudget (⟨fun _ => 1034, 1034⟩ : Budget (roSpec (Dg × Dg) R256)) (roMapThree a b c f) := by
  have h := withinBudget_bindM (withinBudget_roChain_len [dgOf a] 1 rfl) fun pa =>
    withinBudget_bindM (withinBudget_roChain_len [dgOf b] 1 rfl) fun pb =>
    withinBudget_bindM (withinBudget_roChain_len [dgOf c] 1 rfl) fun pc =>
    withinBudget_roLevelThree a b c (fun i => if i = a then pa.nat else if i = b then pb.nat else pc.nat) 7 0 f
  refine withinBudget_mono h ⟨fun _ => ?_, ?_⟩ <;> (unfold Budget.add; dsimp only; decide)

private theorem ledgerThree {H : Comp} {Q : Asked} {l : PanZk.Zkvm.SolanaSquared.Ledger}
    (h : LevelThreeIn H Q 7 0 (accLeaf H l))
    (hr : ∀ e ∈ l, ChainIn H Q Dg.zero (enc e.1 e.2)) : PanZk.Zkvm.SolanaSquared.Book.LedgerIn H Q l :=
  ⟨⟨accLeaf_vals hr, h.1, h.2⟩, hr⟩

private theorem emptyThree {H : Comp} {Q : Asked} (h : LevelThreeIn H Q 7 0 (setLeaf H [])) :
    PanZk.Zkvm.SolanaSquared.Book.SetIn H Q [] :=
  ⟨⟨fun _ hi => absurd rfl hi, h.1, h.2⟩, by simp⟩

/-- Stop at the map's own final table. All tree and cell queries needed
by the ledger are already there, for every input table and coin tape. -/
private theorem roMapThree_queries (a b c : Nat) (f : Nat → Dg) (hf : AtThree a b c f)
    (k : Nat) (tab : RoTable (Dg × Dg) R256) (ω : Fin (powCoins R256 k)) :
    LevelThreeIn (compOfRoTable (lazyRoRun r256_pos k (roMapThree a b c f) tab ω).1)
      (askedOfRoTable (lazyRoRun r256_pos k (roMapThree a b c f) tab ω).1) 7 0 f :=
  (roMapThree_sound a b c f hf k tab ω _ (fun _ _ found => found)).2

/-- The empty set used for the initial done and registration maps
requires no prior query or extension of the table. -/
private theorem emptyThree_from_run (k : Nat) (tab : RoTable (Dg × Dg) R256)
    (ω : Fin (powCoins R256 k)) :
    let out := lazyRoRun r256_pos k (roMapThree 0 0 0 (evalSparse Dg.zero [])) tab ω
    PanZk.Zkvm.SolanaSquared.Book.SetIn (compOfRoTable out.1) (askedOfRoTable out.1) [] := by
  exact emptyThree (roMapThree_queries 0 0 0 (evalSparse Dg.zero [])
    (fun _ h => absurd rfl h) k tab ω)

#assert_std_axioms roMapThree_queries emptyThree_from_run

/-- Result bundle returned by executing `buildCapstoneRoWorld` inside `lazyRoRun` at `R256 = 2^256`. -/
structure CapstoneWorldHashes where
  cmWallet      : Dg
  kHomedBatch   : Dg
  preRootMulti  : Dg
  preRootBatch  : Dg
  postRootBatch : Dg
  outLegWal     : Dg
  noteOutPool   : Dg

/-- Settled 3-account `L2State` containing our Option B `PqQuorumWallet` (500 lamports at slot `1`),
shielded note pool (400 lamports at slot `2`), and native Solana account (100 lamports at slot `3`). -/
def mkCapstoneMultiState (cmWallet : Dg) : L2State where
  accounts :=
    [(wide capstoneWalSlot1,
        .vk ⟨wide capstoneWalletBookKey, none, wide cmWallet, [(native, 500)], 0⟩),
     (wide capstonePoolSlot2,
        .vk ⟨wide capstonePoolBookKey, none, wide Dg.zero, [(native, 400)], 0⟩),
     (wide capstoneNatSlot3,
        .svm 100 none (wide emptyData))]
  done     := []
  registry := []
  vault    := [(native, 1000)]
  fees     := 0
  inbox    := 1
  slot     := 10
  bondPool := 0

/-- Settled `AllHomed` 1-account `L2State` (`kHomedBatch = homeOf false capstoneWalletBookKey ...`)
for Theorem 1's `ClosedStep` batch transition (`slot = 10 → 11`). -/
def mkCapstoneBatchState (kHomed cmWallet : Dg) : L2State where
  accounts :=
    [(wide kHomed,
        .vk ⟨wide capstoneWalletBookKey, none, wide cmWallet, [(native, 500)], 0⟩)]
  done     := []
  registry := []
  vault    := [(native, 500)]
  fees     := 0
  inbox    := 0
  slot     := 10
  bondPool := 0

/-- Settled L1 `Vault` holding `1000` settled lamports (`inbox = 1`) plus `250` untaken direct L1
forced-deposit lamports (`index = 1 ≥ inbox`). -/
def mkCapstoneVault (preRoot : Dg) : Vault where
  deposits  := [(capstoneRecipient, 1000), (capstoneRecipient, 250)]
  inbox     := 1
  exits     := []
  root      := preRoot
  settledAt := 10
  lease     := 20
  wind      := 10
  frozen    := false
  claimed   := []
  reclaimed := []
  escaped   := []
  went      := []
  lamports  := 1250
  shown     := []

/-- L1 `Native Unit` verifier recognizing Option B `PqQuorumWallet` proofs under
`capstoneWalletBookKey` and shielded note spend proofs under `capstonePoolBookKey`. -/
def capstoneNative : PanZk.Zkvm.SolanaSquared.Book.Native Unit where
  signs     := fun _ _ => false
  vk        := fun _ => Dg.zero
  made      := fun _ => false
  runs      := fun _ _ => none
  satisfied := fun _ _ _ _ => false
  admitted  := fun _ _ => false
  cell      := fun _ => Dg.zero
  consentTo := fun _ => 0#400
  carries   := fun _ => none
  ordered   := fun _ => none
  stuck     := fun _ _ _ _ _ _ => false
  proves    := fun vk _ => (vk == capstoneWalletBookKey) || (vk == capstonePoolBookKey)

/-- `OracleComp (roSpec (Dg × Dg) R256)` builder populating both the three-account multi-custody
whole-key state tree (`mkCapstoneMultiState`) and the `AllHomed` batch whole-key state tree
(`mkCapstoneBatchState`) together with its 1-action `.tick` `ClosedStep` and frozen-vault exits. -/
def buildCapstoneRoWorld : OracleComp (roSpec (Dg × Dg) R256) CapstoneWorldHashes := do
  let pol := PanZk.Bushel.PqQuorumWallet.alone
  let ws  := PanZk.Bushel.PqQuorumWallet.three
  -- 1. Option B `PqQuorumWallet` `CommitIn` chains (`alone`, `three`):
  -- No guardians, posters or slots in this fixture. Each empty chain is zero.
  let recovery ← roChain (PanZk.Bushel.PqQuorumWallet.formulaBlocks pol.recovery)
  let polDg ← roChain [Dg.zero, Dg.zero, recovery, Dg.zero]
  let ksDg  ← roChain (PanZk.Bushel.PqQuorumWallet.keysetBlocks ws.keyset)
  let cmWal ← roChain [polDg, ksDg, Dg.zero, Dg.zero, PanZk.Bushel.PqQuorumWallet.walletTag]
  -- 2. `enc` records of the 3 multi-custody accounts (slots 1, 2, 3) and `homeOf` batch account:
  let leafWal  ← roChain (enc (wide capstoneWalSlot1)
    (.vk ⟨wide capstoneWalletBookKey, none, wide cmWal, [(native, 500)], 0⟩))
  let leafPool ← roChain (enc (wide capstonePoolSlot2)
    (.vk ⟨wide capstonePoolBookKey, none, wide Dg.zero, [(native, 400)], 0⟩))
  let leafNat  ← roChain (enc (wide capstoneNatSlot3) (.svm 100 none (wide emptyData)))
  let accRootM ← roMapThree 1 2 3 (evalSparse Dg.zero [(1, leafWal), (2, leafPool), (3, leafNat)])
  let emptyRoot ← roMapThree 0 0 0 (evalSparse Dg.zero [])
  let hdrAccM  ← roChain [accRootM, emptyRoot, ⟨0#64, 1#64, 0#64, 0#64⟩]
  let preRootM ← roChain [hdrAccM, emptyRoot, ⟨1000#64, 10#64, 0#64, 0#64⟩]
  -- 3. `AllHomed` batch state (`kHomed`) and 1-action `.tick` (`slot = 10 → 11`) roots:
  let kHomed    ← roChain (homeOf false capstoneWalletBookKey Dg.zero cmWal 0#64)
  let leafHomed ← roChain (enc (wide kHomed)
    (.vk ⟨wide capstoneWalletBookKey, none, wide cmWal, [(native, 500)], 0⟩))
  let accRootB  ← roMapThree (slotOf kHomed) (slotOf kHomed) (slotOf kHomed) (evalSparse Dg.zero [(slotOf kHomed, leafHomed)])
  let hdrAccB   ← roChain [accRootB, emptyRoot, ⟨0#64, 0#64, 0#64, 0#64⟩]
  let preRootB  ← roChain [hdrAccB, emptyRoot, ⟨500#64, 10#64, 0#64, 0#64⟩]
  let postRootB ← roChain [hdrAccB, emptyRoot, ⟨500#64, 11#64, 0#64, 0#64⟩]
  -- 4. Frozen-vault Option B wallet `outLeg` (`200` lamports at `now = 41`) and shielded `noteOut` (`150` lamports):
  let exTx      ← roChain [capstoneVaultAddr, capstoneWalSlot1, capstoneRecipient, ⟨12#64, 0#64, 0#64, 0#64⟩]
  let outLegWal ← roChain (legOf exTx capstoneWalSlot1 cmWal (-200#64) 0#64 0#64 cmWal
    capstoneWalletBookKey capstoneVaultAddr 0#64 41#64)
  let noteOutP  ← roChain [capstoneVaultAddr, capstonePoolSlot2, capstoneRecipient, Dg.zero,
    capstoneNf0, capstoneNf1, ⟨13#64, 150#64, 0#64, 0#64⟩]
  return ⟨cmWal, kHomed, preRootM, preRootB, postRootB, outLegWal, noteOutP⟩

/-- Three whole-key maps, each charged for eight levels, and all the record and header chains. -/
def capstoneRoBudget : Nat := 3200

theorem withinBudget_buildCapstoneRoWorld :
    WithinBudget (⟨fun _ => capstoneRoBudget, capstoneRoBudget⟩ : Budget (roSpec (Dg × Dg) R256))
      buildCapstoneRoWorld := by
  unfold buildCapstoneRoWorld
  refine withinBudget_mono
    (withinBudget_bindM (withinBudget_roChain_len _ 1 rfl) fun recovery =>
      withinBudget_bindM (withinBudget_roChain_len _ 4 rfl) fun polDg =>
      withinBudget_bindM (withinBudget_roChain_len _ 4 rfl) fun ksDg =>
      withinBudget_bindM (withinBudget_roChain_len _ 5 rfl) fun cmWal =>
      withinBudget_bindM (withinBudget_roChain_len _ 6 rfl) fun leafWal =>
      withinBudget_bindM (withinBudget_roChain_len _ 6 rfl) fun leafPool =>
      withinBudget_bindM (withinBudget_roChain_len _ 6 rfl) fun leafNat =>
      withinBudget_bindM (withinBudget_roMapThree 1 2 3 _) fun accRootM =>
      withinBudget_bindM (withinBudget_roMapThree 0 0 0 (evalSparse Dg.zero [])) fun emptyRoot =>
      withinBudget_bindM (withinBudget_roChain_len _ 3 rfl) fun hdrAccM =>
      withinBudget_bindM (withinBudget_roChain_len _ 3 rfl) fun preRootM =>
      withinBudget_bindM (withinBudget_roChain_len _ 4 rfl) fun kHomed =>
      withinBudget_bindM (withinBudget_roChain_len _ 6 rfl) fun leafHomed =>
      withinBudget_bindM (withinBudget_roMapThree (slotOf kHomed) (slotOf kHomed) (slotOf kHomed) _) fun accRootB =>
      withinBudget_bindM (withinBudget_roChain_len _ 3 rfl) fun hdrAccB =>
      withinBudget_bindM (withinBudget_roChain_len _ 3 rfl) fun preRootB =>
      withinBudget_bindM (withinBudget_roChain_len _ 3 rfl) fun postRootB =>
      withinBudget_bindM (withinBudget_roChain_len _ 4 rfl) fun exTx =>
      withinBudget_bindM (withinBudget_roChain_len _ 8 rfl) fun outLegWal =>
      withinBudget_bindM (withinBudget_roChain_len _ 7 rfl) fun noteOutP =>
      WithinBudget.pure (⟨fun _ => 0, 0⟩ : Budget (roSpec (Dg × Dg) R256))
        (⟨cmWal, kHomed, preRootM, preRootB, postRootB, outLegWal, noteOutP⟩ : CapstoneWorldHashes))
    ⟨fun _ => by unfold Budget.add; dsimp only [capstoneRoBudget]; decide,
     by unfold Budget.add; dsimp only [capstoneRoBudget]; decide⟩

private theorem good_mkCapstoneMultiState (cmWal : Dg) :
    PanZk.Zkvm.SolanaSquared.Book.Good (mkCapstoneMultiState cmWal) where
  ledger := {
    keys := fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact PanZk.Zkvm.SolanaSquared.Book.narrow_wide _
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact PanZk.Zkvm.SolanaSquared.Book.narrow_wide _
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact PanZk.Zkvm.SolanaSquared.Book.narrow_wide _
          · nomatch h3
    accounts := fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact .vk _ ⟨PanZk.Zkvm.SolanaSquared.Book.narrow_wide _, (fun _ hf => nomatch hf),
          PanZk.Zkvm.SolanaSquared.Book.narrow_wide _, by change 0 < 2 ^ 64; decide,
          PanZk.Zkvm.SolanaSquared.Book.GoodPort.one 500 (by decide)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact .vk _ ⟨PanZk.Zkvm.SolanaSquared.Book.narrow_wide _, (fun _ hf => nomatch hf),
            PanZk.Zkvm.SolanaSquared.Book.narrow_wide _, by change 0 < 2 ^ 64; decide,
            PanZk.Zkvm.SolanaSquared.Book.GoodPort.one 400 (by decide)⟩
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact .svm 100 (wide emptyData) (by decide) (PanZk.Zkvm.SolanaSquared.Book.narrow_wide _)
          · nomatch h3
    slots := by
      have hs1 : slot (wide capstoneWalSlot1) = 1 := by
        rw [PanZk.Zkvm.SolanaSquared.Book.slot_wide]; rfl
      have hs2 : slot (wide capstonePoolSlot2) = 2 := by
        rw [PanZk.Zkvm.SolanaSquared.Book.slot_wide]; rfl
      have hs3 : slot (wide capstoneNatSlot3) = 3 := by
        rw [PanZk.Zkvm.SolanaSquared.Book.slot_wide]; rfl
      refine List.Pairwise.cons (fun x hx => ?_)
        (List.Pairwise.cons (fun x hx => ?_)
          (List.Pairwise.cons (fun _ hx => nomatch hx) List.Pairwise.nil))
      · rcases List.mem_cons.mp hx with rfl | h2
        · rw [hs1, hs2]; decide
        · rcases List.mem_cons.mp h2 with rfl | h3
          · rw [hs1, hs3]; decide
          · nomatch h3
      · rcases List.mem_cons.mp hx with rfl | h3
        · rw [hs2, hs3]; decide
        · nomatch h3
  }
  done     := ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
  registry := ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
  vault    := ⟨1000, by decide, rfl⟩
  fees := by dsimp only [mkCapstoneMultiState, mkCapstoneBatchState]; decide
  inbox := by dsimp only [mkCapstoneMultiState, mkCapstoneBatchState]; decide
  slot := by dsimp only [mkCapstoneMultiState, mkCapstoneBatchState]; decide
  bond := by dsimp only [mkCapstoneMultiState, mkCapstoneBatchState]; decide

private theorem good_mkCapstoneBatchState (kHomed cmWal : Dg) :
    PanZk.Zkvm.SolanaSquared.Book.Good (mkCapstoneBatchState kHomed cmWal) where
  ledger := {
    keys := fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact PanZk.Zkvm.SolanaSquared.Book.narrow_wide _
      · nomatch h1
    accounts := fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact .vk _ ⟨PanZk.Zkvm.SolanaSquared.Book.narrow_wide _, (fun _ hf => nomatch hf),
          PanZk.Zkvm.SolanaSquared.Book.narrow_wide _, by change 0 < 2 ^ 64; decide,
          PanZk.Zkvm.SolanaSquared.Book.GoodPort.one 500 (by decide)⟩
      · nomatch h1
    slots := List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  }
  done     := ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
  registry := ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
  vault    := ⟨500, by decide, rfl⟩
  fees := by dsimp only [mkCapstoneMultiState, mkCapstoneBatchState]; decide
  inbox := by dsimp only [mkCapstoneMultiState, mkCapstoneBatchState]; decide
  slot := by dsimp only [mkCapstoneMultiState, mkCapstoneBatchState]; decide
  bond := by dsimp only [mkCapstoneMultiState, mkCapstoneBatchState]; decide

private theorem toyChecks_two_of_three_quorum (msg : PanZk.Bushel.PqSmartWallet.Bytes) :
    PanZk.Bushel.PqSmartWallet.quorum PanZk.Bushel.PqQuorumWallet.toyChecks.sv
      PanZk.Bushel.PqQuorumWallet.three.keyset msg
      PanZk.Bushel.PqQuorumWallet.three.keyset.k
      (PanZk.Bushel.PqQuorumWallet.by_ [(0, 1), (2, 3)] msg) = true := by
  simp [PanZk.Bushel.PqSmartWallet.quorum, PanZk.Bushel.PqQuorumWallet.three,
    PanZk.Bushel.PqQuorumWallet.by_, PanZk.Bushel.PqQuorumWallet.toyChecks,
    PanZk.Bushel.PqSmartWallet.signedBy, PanZk.Bushel.PqSmartWallet.distinct]

/-- For **every** random-oracle tape `ω`, executing `buildCapstoneRoWorld` produces a table `tab`
and `CapstoneWorldHashes` simultaneously satisfying `Reached`, `Under`, `Stands`, four distinct
`SettledHolderWitness` custody classes (Option B `PqQuorumWallet`, shielded note spend, untaken
direct L1 forced deposit, and native Solana account), `AllHomed`, and `ClosedStep`! -/
theorem buildCapstoneRoWorld_all_invariants
    (ω : Fin (powCoins R256 capstoneRoBudget)) :
    let (tab, wh) := lazyRoRun r256_pos capstoneRoBudget buildCapstoneRoWorld [] ω
    let H := compOfRoTable tab
    let Q := askedOfRoTable tab
    let sM := mkCapstoneMultiState wh.cmWallet
    let vM := mkCapstoneVault wh.preRootMulti
    let sB := mkCapstoneBatchState wh.kHomedBatch wh.cmWallet
    Reached H Q capstoneNative capstoneVaultAddr vM ∧
    Under H Q vM sM ∧
    Nonempty (SettledHolderWitness H Q capstoneNative PanZk.Bushel.PqQuorumWallet.toyChecks
      capstoneWalletBookKey capstoneVaultAddr vM sM capstoneRecipient 200) ∧
    Nonempty (SettledHolderWitness H Q capstoneNative PanZk.Bushel.PqQuorumWallet.toyChecks
      capstoneWalletBookKey capstoneVaultAddr vM sM capstoneRecipient 150) ∧
    Nonempty (SettledHolderWitness H Q capstoneNative PanZk.Bushel.PqQuorumWallet.toyChecks
      capstoneWalletBookKey capstoneVaultAddr vM sM capstoneRecipient 250) ∧
    Nonempty (SettledHolderWitness H Q capstoneNative PanZk.Bushel.PqQuorumWallet.toyChecks
      capstoneWalletBookKey capstoneVaultAddr vM sM capstoneNatSlot3 100) ∧
    AllHomed (bookCfg H Q []) (closedBackend H Q id capstoneInst) sB ∧
    PanZk.Zkvm.SolanaSquared.Book.StateIn H Q sB ∧
    PanZk.Zkvm.SolanaSquared.Book.RootIn H Q sB ∧
    wh.preRootBatch = rootOf H sB ∧
    ClosedStep H Q id wh.preRootBatch capstoneInst wh.postRootBatch
      (1#64 :: (Dg.zero.words ++ ((chain H (inBlocks [])).words ++ (chain H (outBlocks [])).words))) := by
  have hEns : RoEnsures buildCapstoneRoWorld (fun H Q wh =>
      let pol := PanZk.Bushel.PqQuorumWallet.alone
      let ws  := PanZk.Bushel.PqQuorumWallet.three
      PanZk.Bushel.PqQuorumWallet.Stands H Q pol ws wh.cmWallet ∧
      PanZk.Zkvm.SolanaSquared.Book.StateIn H Q (mkCapstoneMultiState wh.cmWallet) ∧
      PanZk.Zkvm.SolanaSquared.Book.RootIn H Q (mkCapstoneMultiState wh.cmWallet) ∧
      wh.preRootMulti = rootOf H (mkCapstoneMultiState wh.cmWallet) ∧
      PanZk.Bushel.PqQuorumWallet.OutIn H Q capstoneVaultAddr (wide capstoneWalSlot1)
        capstoneWalletBookKey capstoneRecipient wh.cmWallet wh.cmWallet (-200#64)
        ⟨wide capstoneWalletBookKey, none, wide wh.cmWallet, [(native, 500)], 0⟩ 0 41#64 ∧
      wh.outLegWal = PanZk.Bushel.PqQuorumWallet.outLeg H capstoneVaultAddr (wide capstoneWalSlot1)
        capstoneWalletBookKey capstoneRecipient wh.cmWallet wh.cmWallet (-200#64)
        ⟨wide capstoneWalletBookKey, none, wide wh.cmWallet, [(native, 500)], 0⟩ 0 41#64 ∧
      wh.noteOutPool = noteOut H capstoneVaultAddr capstonePoolSlot2 capstoneRecipient Dg.zero
        capstoneNf0 capstoneNf1 150 ∧
      wh.kHomedBatch = chain H (homeOf false capstoneWalletBookKey Dg.zero wh.cmWallet 0#64) ∧
      PanZk.Zkvm.SolanaSquared.Book.StateIn H Q (mkCapstoneBatchState wh.kHomedBatch wh.cmWallet) ∧
      PanZk.Zkvm.SolanaSquared.Book.RootIn H Q (mkCapstoneBatchState wh.kHomedBatch wh.cmWallet) ∧
      wh.preRootBatch = rootOf H (mkCapstoneBatchState wh.kHomedBatch wh.cmWallet) ∧
      ClosedStep H Q id wh.preRootBatch capstoneInst wh.postRootBatch
        (1#64 :: (Dg.zero.words ++ ((chain H (inBlocks [])).words ++ (chain H (outBlocks [])).words)))) := by
    unfold buildCapstoneRoWorld
    intro k tab₀ ω₀ tabF hExt
    let pol := PanZk.Bushel.PqQuorumWallet.alone
    let ws := PanZk.Bushel.PqQuorumWallet.three
    have hChain :=
      roEnsures_bind (roEnsures_chain (PanZk.Bushel.PqQuorumWallet.formulaBlocks pol.recovery)) fun recovery =>
      roEnsures_bind (roEnsures_chain [Dg.zero, Dg.zero, recovery, Dg.zero]) fun polDg =>
      roEnsures_bind (roEnsures_chain (PanZk.Bushel.PqQuorumWallet.keysetBlocks ws.keyset)) fun ksDg =>
      roEnsures_bind (roEnsures_chain [polDg, ksDg, Dg.zero, Dg.zero, PanZk.Bushel.PqQuorumWallet.walletTag]) fun cmWal =>
      roEnsures_bind (roEnsures_chain (enc (wide capstoneWalSlot1)
        (.vk ⟨wide capstoneWalletBookKey, none, wide cmWal, [(native, 500)], 0⟩))) fun leafWal =>
      roEnsures_bind (roEnsures_chain (enc (wide capstonePoolSlot2)
        (.vk ⟨wide capstonePoolBookKey, none, wide Dg.zero, [(native, 400)], 0⟩))) fun leafPool =>
      roEnsures_bind (roEnsures_chain (enc (wide capstoneNatSlot3) (.svm 100 none (wide emptyData)))) fun leafNat =>
      roEnsures_bind (roMapThree_sound 1 2 3 (evalSparse Dg.zero [(1, leafWal), (2, leafPool), (3, leafNat)]) (by intro i hi; by_cases h : i = 1 ∨ i = 2 ∨ i = 3; exact h; simp only [not_or] at h; simp [evalSparse, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2] at hi)) fun accRootM =>
      roEnsures_bind (roMapThree_sound 0 0 0 (evalSparse Dg.zero []) (by intro i hi; exact absurd rfl hi)) fun emptyRoot =>
      roEnsures_bind (roEnsures_chain [accRootM, emptyRoot, ⟨0#64, 1#64, 0#64, 0#64⟩]) fun hdrAccM =>
      roEnsures_bind (roEnsures_chain [hdrAccM, emptyRoot, ⟨1000#64, 10#64, 0#64, 0#64⟩]) fun preRootM =>
      roEnsures_bind (roEnsures_chain (homeOf false capstoneWalletBookKey Dg.zero cmWal 0#64)) fun kHomed =>
      roEnsures_bind (roEnsures_chain (enc (wide kHomed)
        (.vk ⟨wide capstoneWalletBookKey, none, wide cmWal, [(native, 500)], 0⟩))) fun leafHomed =>
      roEnsures_bind (roMapThree_sound (slotOf kHomed) (slotOf kHomed) (slotOf kHomed) (evalSparse Dg.zero [(slotOf kHomed, leafHomed)]) (by intro i hi; by_cases h : i = slotOf kHomed; exact Or.inl h; simp [evalSparse, Ne.symm h] at hi)) fun accRootB =>
      roEnsures_bind (roEnsures_chain [accRootB, emptyRoot, ⟨0#64, 0#64, 0#64, 0#64⟩]) fun hdrAccB =>
      roEnsures_bind (roEnsures_chain [hdrAccB, emptyRoot, ⟨500#64, 10#64, 0#64, 0#64⟩]) fun preRootB =>
      roEnsures_bind (roEnsures_chain [hdrAccB, emptyRoot, ⟨500#64, 11#64, 0#64, 0#64⟩]) fun postRootB =>
      roEnsures_bind (roEnsures_chain [capstoneVaultAddr, capstoneWalSlot1, capstoneRecipient, ⟨12#64, 0#64, 0#64, 0#64⟩]) fun exTx =>
      roEnsures_bind (roEnsures_chain (legOf exTx capstoneWalSlot1 cmWal (-200#64) 0#64 0#64 cmWal
        capstoneWalletBookKey capstoneVaultAddr 0#64 41#64)) fun outLegWal =>
      roEnsures_bind (roEnsures_chain [capstoneVaultAddr, capstonePoolSlot2, capstoneRecipient, Dg.zero,
        capstoneNf0, capstoneNf1, ⟨13#64, 150#64, 0#64, 0#64⟩]) fun noteOutP =>
      roEnsures_pure (⟨cmWal, kHomed, preRootM, preRootB, postRootB, outLegWal, noteOutP⟩ : CapstoneWorldHashes)
    obtain ⟨recovery, ⟨hRecE, hRecI⟩,
            polDg, ⟨hPolE, hPolI⟩,
            ksDg,  ⟨hKsE,  hKsI⟩,
            cmWal, ⟨hCmE,  hCmI⟩,
            leafWal,  ⟨hLwE, hLwI⟩,
            leafPool, ⟨hLpE, hLpI⟩,
            leafNat,  ⟨hLnE, hLnI⟩,
            accRootM, ⟨hArME, hArMI⟩,
            emptyRoot, ⟨hEmE, hEmI⟩,
            hdrAccM,  ⟨hHaME, hHaMI⟩,
            preRootM, ⟨hPrME, hPrMI⟩,
            kHomed,   ⟨hKhE, hKhI⟩,
            leafHomed, ⟨hLhE, hLhI⟩,
            accRootB, ⟨hArBE, hArBI⟩,
            hdrAccB,  ⟨hHaBE, hHaBI⟩,
            preRootB, ⟨hPrBE, hPrBI⟩,
            postRootB, ⟨hPoBE, hPoBI⟩,
            exTx,     ⟨hExE, hExI⟩,
            outLegWal, ⟨hOlE, hOlI⟩,
            noteOutP, ⟨hNoE, _⟩,
            hOutEq⟩ := hChain k tab₀ ω₀ tabF hExt
    rw [hOutEq]
    dsimp only
    let H := compOfRoTable tabF
    let Q := askedOfRoTable tabF
    -- 1. `Stands H Q alone three cmWal`:
    rw [hRecE] at hPolE hPolI
    rw [hPolE, hKsE] at hCmE hCmI
    have hStands : PanZk.Bushel.PqQuorumWallet.Stands H Q
        PanZk.Bushel.PqQuorumWallet.alone PanZk.Bushel.PqQuorumWallet.three cmWal :=
      ⟨PanZk.Bushel.PqQuorumWallet.toys_fit.1,
       PanZk.Bushel.PqQuorumWallet.toys_fit.2.1,
       rfl,
       ⟨trivial, trivial, hRecI, hPolI, hKsI, by simp [PanZk.Bushel.PqQuorumWallet.three], trivial, hCmI⟩,
       hCmE⟩
    -- 2. `StateIn` & `RootIn` for `mkCapstoneMultiState cmWal`:
    have hSparseEqM : evalSparse Dg.zero [(1, leafWal), (2, leafPool), (3, leafNat)] =
        accLeaf H (mkCapstoneMultiState cmWal).accounts := by
      funext i
      rw [hLwE, hLpE, hLnE]
      unfold evalSparse accLeaf mkCapstoneMultiState
      have hs1 : slot (wide capstoneWalSlot1) = 1 := by rw [PanZk.Zkvm.SolanaSquared.Book.slot_wide]; rfl
      have hs2 : slot (wide capstonePoolSlot2) = 2 := by rw [PanZk.Zkvm.SolanaSquared.Book.slot_wide]; rfl
      have hs3 : slot (wide capstoneNatSlot3) = 3 := by rw [PanZk.Zkvm.SolanaSquared.Book.slot_wide]; rfl
      dsimp only [List.find?]
      rw [hs1, hs2, hs3]
      cases (1 == i) <;> cases (2 == i) <;> cases (3 == i) <;> rfl
    have hEmptySetEq : evalSparse Dg.zero [] = setLeaf H ([] : List PanZk.Zkvm.SolanaSquared.Digest) := rfl
    rw [hSparseEqM] at hArME hArMI
    rw [hEmptySetEq] at hEmE hEmI
    have hStateInM : PanZk.Zkvm.SolanaSquared.Book.StateIn H Q (mkCapstoneMultiState cmWal) :=
      ⟨ledgerThree hArMI (fun e he => by
        rcases List.mem_cons.mp he with rfl | h1
        · exact hLwI
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hLpI
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hLnI
            · nomatch h3),
       emptyThree hEmI, emptyThree hEmI,
       fun e he _ _ _ _ hMint => by
        rcases List.mem_cons.mp he with rfl | h1
        · cases hMint
        · rcases List.mem_cons.mp h1 with rfl | h2
          · cases hMint
          · rcases List.mem_cons.mp h2 with rfl | h3
            · cases hMint
            · nomatch h3⟩
    rw [hArME, hEmE] at hHaME hHaMI
    have hHdrMEq : nar (header (commit H) (mkCapstoneMultiState cmWal)).accountTreeRoot = hdrAccM := by
      simp only [header, commit, nar_wide, mkCapstoneMultiState, w64]
      exact hHaME.symm
    rw [← hHdrMEq, hEmE] at hPrME hPrMI
    have hRootInM : PanZk.Zkvm.SolanaSquared.Book.RootIn H Q (mkCapstoneMultiState cmWal) :=
      ⟨hHaMI, hPrMI⟩
    have hPreMEq : preRootM = rootOf H (mkCapstoneMultiState cmWal) := by
      simp only [rootOf, PanZk.Zkvm.SolanaSquared.Book.headerRoot, header, commit, nar_wide] at hPrME ⊢
      exact hPrME
    -- 3. `OutIn` and `outLeg` / `noteOut` for Option B wallet and shielded pool:
    have hExEq : exTx = exitTx H capstoneVaultAddr capstoneWalSlot1 capstoneRecipient := hExE
    rw [hExEq, ← nar_wide capstoneWalSlot1] at hOlE hOlI
    have hZeroAdd : w64 0 + w64 0 = (0#64 : Word) := rfl
    have hOutIn : PanZk.Bushel.PqQuorumWallet.OutIn H Q capstoneVaultAddr (wide capstoneWalSlot1)
        capstoneWalletBookKey capstoneRecipient cmWal cmWal (-200#64)
        ⟨wide capstoneWalletBookKey, none, wide cmWal, [(native, 500)], 0⟩ 0 41#64 := by
      unfold PanZk.Bushel.PqQuorumWallet.OutIn
      dsimp only
      rw [hZeroAdd]
      exact hOlI
    have hOutLegEq : outLegWal = PanZk.Bushel.PqQuorumWallet.outLeg H capstoneVaultAddr
        (wide capstoneWalSlot1) capstoneWalletBookKey capstoneRecipient cmWal cmWal (-200#64)
        ⟨wide capstoneWalletBookKey, none, wide cmWal, [(native, 500)], 0⟩ 0 41#64 := by
      unfold PanZk.Bushel.PqQuorumWallet.outLeg exitLeg
      dsimp only
      rw [hZeroAdd]
      exact hOlE
    -- 4. `StateIn`, `RootIn`, and 1-action `.tick` `ClosedStep` for `mkCapstoneBatchState kHomed cmWal`:
    have hSparseEqB : evalSparse Dg.zero [(slotOf kHomed, leafHomed)] =
        accLeaf H (mkCapstoneBatchState kHomed cmWal).accounts := by
      funext i
      rw [hLhE]
      unfold evalSparse accLeaf mkCapstoneBatchState
      dsimp only [List.find?]
      rw [PanZk.Zkvm.SolanaSquared.Book.slot_wide]
      cases (slotOf kHomed == i) <;> rfl
    rw [hSparseEqB] at hArBE hArBI
    have hStateInB : PanZk.Zkvm.SolanaSquared.Book.StateIn H Q (mkCapstoneBatchState kHomed cmWal) :=
      ⟨ledgerThree hArBI (fun e he => by
        rcases List.mem_cons.mp he with rfl | h1
        · exact hLhI
        · nomatch h1),
       emptyThree hEmI, emptyThree hEmI,
       fun e he _ _ _ _ hMint => by
        rcases List.mem_cons.mp he with rfl | h1
        · cases hMint
        · nomatch h1⟩
    rw [hArBE, hEmE] at hHaBE hHaBI
    have hHdrBEq : nar (header (commit H) (mkCapstoneBatchState kHomed cmWal)).accountTreeRoot = hdrAccB := by
      simp only [header, commit, nar_wide, mkCapstoneBatchState, w64]
      exact hHaBE.symm
    rw [← hHdrBEq, hEmE] at hPrBE hPrBI
    have hRootInB : PanZk.Zkvm.SolanaSquared.Book.RootIn H Q (mkCapstoneBatchState kHomed cmWal) :=
      ⟨hHaBI, hPrBI⟩
    have hPreBEq : preRootB = rootOf H (mkCapstoneBatchState kHomed cmWal) := by
      simp only [rootOf, PanZk.Zkvm.SolanaSquared.Book.headerRoot, header, commit, nar_wide] at hPrBE ⊢
      exact hPrBE
    -- Build 1-action `.tick` `ClosedStep` advancing `slot = 10#64` to `11#64`:
    let cx₀ : Cx := {
      acc   := mapRoot H (accLeaf H (mkCapstoneBatchState kHomed cmWal).accounts)
      done  := mapRoot H (setLeaf H [])
      reg   := mapRoot H (setLeaf H [])
      inst  := capstoneInst
      tx    := Dg.zero
      nm    := Dg.zero
      ev    := Dg.zero
      pay   := Dg.zero
      vault := 500#64
      fees  := 0#64
      inbox := 0#64
      slot  := 10#64
      bond  := 0#64
      fn    := 0#64
      fa    := 0#64
      fv    := 0#64
      op    := 0#64
      wr    := 0#64
    }
    have hAccBlk : accBlocks cx₀ =
        [mapRoot H (accLeaf H (mkCapstoneBatchState kHomed cmWal).accounts),
         mapRoot H (setLeaf H []), ⟨0#64, 0#64, 0#64, 0#64⟩] := rfl
    have hAccBlk₁ : accBlocks { cx₀ with slot := 11#64 } = accBlocks cx₀ := rfl
    have hCxTop₀ : topBlocks H cx₀ =
        [nar (header (commit H) (mkCapstoneBatchState kHomed cmWal)).accountTreeRoot,
         mapRoot H (setLeaf H []), ⟨500#64, 10#64, 0#64, 0#64⟩] := by
      simp [topBlocks, accBlocks, cx₀, header, commit, nar_wide, mkCapstoneBatchState, w64]
    have hCxTop₁ : topBlocks H { cx₀ with slot := 11#64 } =
        [hdrAccB, emptyRoot, ⟨500#64, 11#64, 0#64, 0#64⟩] := by
      rw [← hHdrBEq, hEmE]
      simp [topBlocks, accBlocks, cx₀, header, commit, nar_wide, mkCapstoneBatchState, w64, H]
    have hRunTick : Run H Q 4 cx₀ { acts := 1 } postRootB := by
      have hStep : PanZk.Zkvm.SolanaSquared.Book.Step H Q 4 cx₀ { acts := 1 } { cx₀ with slot := 10#64 + 1#64 } :=
        PanZk.Zkvm.SolanaSquared.Book.Step.tick cx₀ rfl (by change (10#64 : Word) + 1#64 ≠ 0#64; decide)
      have h11 : (10#64 : Word) + 1#64 = 11#64 := rfl
      rw [h11] at hStep
      have hHalt : Run H Q 3 { cx₀ with slot := 11#64 } {} (chain H (topBlocks H { cx₀ with slot := 11#64 })) :=
        Run.halt { cx₀ with slot := 11#64 } rfl (by rw [hAccBlk₁, hAccBlk]; exact hHaBI)
          (by rw [hCxTop₁]; exact hPoBI)
      rw [hCxTop₁, ← hPoBE] at hHalt
      simpa [Left.add] using Run.more hStep hHalt
    have hBookStep : BookStep H Q preRootB capstoneInst postRootB { acts := 1 } :=
      ⟨4, cx₀, rfl, rfl, by rw [hAccBlk]; exact hHaBI, by rw [hCxTop₀]; exact hPrBI,
       by rw [hCxTop₀, ← hPrBE], hRunTick⟩
    have hClosed : ClosedStep H Q id preRootB capstoneInst postRootB
        (1#64 :: (Dg.zero.words ++ ((chain H (inBlocks [])).words ++ (chain H (outBlocks [])).words))) :=
      ⟨{ acts := 1 }, hBookStep, ⟨trivial, trivial, trivial⟩,
       ⟨(0#64, 0#64, 0#64), capstone_runsHere, [], (fun _ h => nomatch h), trivial, rfl⟩,
       rfl⟩
    exact ⟨hStands, hStateInM, hRootInM, hPreMEq, hOutIn, hOutLegEq, hNoE,
      hKhE, hStateInB, hRootInB, hPreBEq, hClosed⟩
  -- Specialize `hEns` at `tabFinal = tab`!
  let res := lazyRoRun r256_pos capstoneRoBudget buildCapstoneRoWorld [] ω
  obtain ⟨hStands, hStInM, hRtInM, hPreMEq, hOutIn, hOutLegEq, hNoEq,
          hKhEq, hStInB, hRtInB, hPreBEq, hClosed⟩ :=
    hEns capstoneRoBudget [] ω res.1 (fun _ _ h => h)
  let H := compOfRoTable res.1
  let Q := askedOfRoTable res.1
  let sM := mkCapstoneMultiState res.2.cmWallet
  let vM := mkCapstoneVault res.2.preRootMulti
  let sB := mkCapstoneBatchState res.2.kHomedBatch res.2.cmWallet
  -- 1. `Reached H Q capstoneNative capstoneVaultAddr vM`:
  have hReach0 : Reached H Q capstoneNative capstoneVaultAddr
      ⟨[], 0, [], Dg.zero, 0, 20, 10, false, [], [], [], [], 0, []⟩ :=
    .opened Dg.zero 0 20 10
  have hReach1 := Reached.then_ 1 hReach0
    (.deposit _ capstoneRecipient 1000 rfl)
  have hReach2 := Reached.then_ 2 hReach1
    (.deposit _ capstoneRecipient 250 rfl)
  have hReach3 : Reached H Q capstoneNative capstoneVaultAddr vM :=
    Reached.then_ 10 hReach2
      (.settle _ 1 [] res.2.preRootMulti rfl (Nat.zero_le 1) (by decide) (by decide))
  -- 2. `Under H Q vM sM`:
  have hUnder : Under H Q vM sM :=
    ⟨good_mkCapstoneMultiState res.2.cmWallet, hStInM, hRtInM, hPreMEq,
     by change (1000 : Int) = 1000; rfl,
     by change (1000 : Int) = 1000 - 0; rfl⟩
  -- 3. Four simultaneous `SettledHolderWitness` instances on `(vM, sM)`:
  have hBookMade : PanZk.Bushel.PqQuorumWallet.BookMade H Q
      PanZk.Bushel.PqQuorumWallet.toyChecks capstoneNative capstoneWalletBookKey := by
    intro _ _
    dsimp only [capstoneNative]
    decide
  have hWalStands : PanZk.Bushel.PqQuorumWallet.Stands H Q
      PanZk.Bushel.PqQuorumWallet.alone PanZk.Bushel.PqQuorumWallet.three
      (stand vM.went (slot (wide capstoneWalSlot1)) (nar (wide res.2.cmWallet))) := by
    dsimp only [vM, mkCapstoneVault, stand]
    rw [nar_wide]
    exact hStands
  have hWitOptB : SettledHolderWitness H Q capstoneNative PanZk.Bushel.PqQuorumWallet.toyChecks
      capstoneWalletBookKey capstoneVaultAddr vM sM capstoneRecipient 200 :=
    .optionBDeviceQuorum (wide capstoneWalSlot1)
      ⟨wide capstoneWalletBookKey, none, wide res.2.cmWallet, [(native, 500)], 0⟩
      (-200#64) PanZk.Bushel.PqQuorumWallet.alone PanZk.Bushel.PqQuorumWallet.three
      (PanZk.Bushel.PqQuorumWallet.by_ [(0, 1), (2, 3)]
        (PanZk.Bushel.PqQuorumWallet.signedBytes
          (PanZk.Bushel.PqQuorumWallet.outLeg H capstoneVaultAddr (wide capstoneWalSlot1)
            capstoneWalletBookKey capstoneRecipient
            (PanZk.Bushel.PqQuorumWallet.commit H PanZk.Bushel.PqQuorumWallet.alone PanZk.Bushel.PqQuorumWallet.three)
            (PanZk.Bushel.PqQuorumWallet.commit H PanZk.Bushel.PqQuorumWallet.alone PanZk.Bushel.PqQuorumWallet.three)
            (-200#64) ⟨wide capstoneWalletBookKey, none, wide res.2.cmWallet, [(native, 500)], 0⟩ 0 41#64)))
      hBookMade
      (.head _)
      (nar_wide _)
      (fun _ hm => nomatch hm)
      hWalStands
      rfl
      (by dsimp only [vM, sM, mkCapstoneVault, mkCapstoneMultiState]; decide)
      (by decide)
      (by decide)
      (by dsimp only [vM, mkCapstoneVault, legs, sM, mkCapstoneMultiState]; rw [← hStands.is]; exact hOutIn)
      (toyChecks_two_of_three_quorum _)
      (by dsimp only [vM, mkCapstoneVault, out, lam, Account.holds, net]; decide)
  have hWitNote : SettledHolderWitness H Q capstoneNative PanZk.Bushel.PqQuorumWallet.toyChecks
      capstoneWalletBookKey capstoneVaultAddr vM sM capstoneRecipient 150 :=
    .shieldedNoteSpend (wide capstonePoolSlot2)
      ⟨wide capstonePoolBookKey, none, wide Dg.zero, [(native, 400)], 0⟩
      capstoneNf0 capstoneNf1
      (.tail _ (.head _))
      (by rw [nar_wide capstonePoolBookKey]; dsimp only [capstoneNative]; decide)
      ⟨(fun hm => nomatch hm), fun hm => nomatch hm⟩
      (by decide)
      (by decide)
      (by dsimp only [vM, mkCapstoneVault, out, lam, Account.holds, net]; decide)
  have hWitDep : SettledHolderWitness H Q capstoneNative PanZk.Bushel.PqQuorumWallet.toyChecks
      capstoneWalletBookKey capstoneVaultAddr vM sM capstoneRecipient 250 :=
    .untakenL1Deposit 1 (by decide) (by dsimp only [vM, mkCapstoneVault]; decide) rfl (fun hm => nomatch hm)
  have hWitNat : SettledHolderWitness H Q capstoneNative PanZk.Bushel.PqQuorumWallet.toyChecks
      capstoneWalletBookKey capstoneVaultAddr vM sM capstoneNatSlot3 100 :=
    .nativeOrTokenTakes (wide capstoneNatSlot3) (.svm 100 none (wide emptyData)) (some (.address capstoneNatSlot3))
      (.tail _ (.tail _ (.head _)))
      (by
        have hTake := Takes.itself (H := H) (Q := Q) (N := capstoneNative) (vault := capstoneVaultAddr)
          capstoneNatSlot3 (nar (wide emptyData)) ⟨1#64, w64 100, 0#64, 0#64⟩ Dg.zero Dg.zero Dg.zero
          0 _ (Or.inl rfl) (Or.inl rfl)
        have hLam : PanZk.Zkvm.SolanaSquared.Book.lamportsOf
            [capstoneNatSlot3, nar (wide emptyData), ⟨1#64, w64 100, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero] = 100 := by
          decide
        rw [hLam] at hTake
        dsimp only [vM, mkCapstoneVault, out, enc]
        rw [nar_wide capstoneNatSlot3]
        exact hTake)
      (by decide)
      (by dsimp only [vM, mkCapstoneVault, out, lam, Account.holds, net]; decide)
  -- 4. `AllHomed` on `sB`:
  have hAllHomed : AllHomed (bookCfg H Q []) (closedBackend H Q id capstoneInst) sB := by
    intro k v hGet
    dsimp only [sB, mkCapstoneBatchState, PanZk.Zkvm.SolanaSquared.get] at hGet
    by_cases hk : wide res.2.kHomedBatch = k
    · subst hk
      rw [ite_eq_left rfl] at hGet
      injection hGet with hv
      injection hv with hv
      subst v
      refine ⟨wide capstoneWalletBookKey, wide res.2.cmWallet, 0, ?_, .here _⟩
      dsimp only [bookCfg]
      rw [nar_wide, nar_wide]
      exact congrArg wide hKhEq
    · rw [ite_eq_right hk] at hGet
      nomatch hGet
  exact ⟨hReach3, hUnder, ⟨hWitOptB⟩, ⟨hWitNote⟩, ⟨hWitDep⟩, ⟨hWitNat⟩,
    hAllHomed, hStInB, hRtInB, hPreBEq, hClosed⟩

private theorem capstone_tape_fits : 1 + capstoneRoBudget < R256 := by
  have h12 : 1 + capstoneRoBudget < 2 ^ 12 := by decide
  exact Nat.lt_of_lt_of_le h12 (Nat.pow_le_pow_right (by decide) (by decide : 12 ≤ 256))

-- Later statements use the tape symbolically. Avoid normalizing its entire coin space.
attribute [local irreducible] capstoneRoBudget

/-- Concrete `RoTable` and `CapstoneWorldHashes` generated inside `lazyRoRun` over `R256 = 2^256`. -/
def capstoneRoResult : RoTable (Dg × Dg) R256 × CapstoneWorldHashes :=
  lazyRoRun r256_pos capstoneRoBudget buildCapstoneRoWorld []
    (ascendingRoTape capstoneRoBudget 1 capstone_tape_fits)

def capstoneTab : RoTable (Dg × Dg) R256 := capstoneRoResult.1
def capstoneHashes : CapstoneWorldHashes := capstoneRoResult.2
def capstoneH : Comp := compOfRoTable capstoneTab
def capstoneQ : Asked := askedOfRoTable capstoneTab

theorem capstone_not_broken : ¬ Broken capstoneH capstoneQ := by
  intro hBr
  have hBad := broken_compOfRoTable_imp_roBad capstoneTab hBr
  have ⟨hNoZ, hNoC⟩ := ascendingRoTape_no_broken capstoneRoBudget 1 Nat.zero_lt_one capstone_tape_fits
    buildCapstoneRoWorld withinBudget_buildCapstoneRoWorld (Nat.le_refl _) []
    (fun _ hm => nomatch hm) rfl
  change roZeroHit capstoneTab = false at hNoZ
  change roCollision capstoneTab = false at hNoC
  rw [hNoZ, hNoC] at hBad
  cases hBad

open Classical in
/-- Concrete RBR Fiat–Shamir L1 verifier over `roSpec Nat 16` (`d_rbr = 1`, `ε_rbr = 1 / 16`):
accepts a `Nat` Fiat–Shamir transcript tag `tr` when EITHER the queried challenge `roLookup tr tab_fs`
hit the bad RBR root `0 ∈ Fin 16`, OR `ClosedStep` holds on `(compOfRoTable tab_ro, askedOfRoTable tab_ro)`. -/
noncomputable def capstoneRbrVerifier (P : Permutation) : L1RbrVerifier Nat Nat 16 P where
  rPos     := by decide
  d_rbr    := 1
  rbrBad   := fun _ r => r.val == 0
  degBound := fun _ => by decide
  accepts  := fun tab_ro tab_fs tr pre inst post nActs ds es =>
    let H := compOfRoTable tab_ro
    let Q := askedOfRoTable tab_ro
    (match roLookup tr tab_fs with
     | some r => r.val == 0
     | none   => false) ||
    decide (ClosedStep H Q P pre inst post
      (nActs :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))
  rbrSound := by
    intro tab_ro tab_fs tr pre inst post nActs ds es hAcc
    rcases Bool.or_eq_true_iff.mp hAcc with hFsHit | hClosedB
    · refine Or.inl ?_
      cases hL : roLookup tr tab_fs with
      | none => rw [hL] at hFsHit; cases hFsHit
      | some r =>
        rw [hL] at hFsHit
        unfold roRbrHit
        exact List.any_eq_true.mpr ⟨(tr, r), roLookup_some_mem hL, hFsHit⟩
    · exact Or.inr (of_decide_eq_true hClosedB)

/-- Settled L1 batch context over `capstoneHashes` (`AllHomed`, `Good`, `StateIn`, `RootIn`). -/
def capstoneBatchContext : SettledBatchContext where
  P           := id
  cfgDeposits := []
  inst        := capstoneInst
  preState    := mkCapstoneBatchState capstoneHashes.kHomedBatch capstoneHashes.cmWallet
  good        := good_mkCapstoneBatchState _ _

/-- Lift `buildCapstoneRoWorld` into the full 4-oracle `solanaSquaredOracleSpec` to produce
`(mkCapstoneVault preRootMulti, mkCapstoneMultiState cmWallet)` under `100%` off-chain halt. -/
def capstoneHaltedEnvComp :
    OracleComp
      (solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
      (Vault × L2State) :=
  let liftHash : Lens (roSpec (Dg × Dg) R256)
      (solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool) :=
    Lens.comp roCartesianLens.toLens (Lens.inl _ _)
  (buildCapstoneRoWorld.liftLens liftHash).map fun wh =>
    (mkCapstoneVault wh.preRootMulti, mkCapstoneMultiState wh.cmWallet)

private theorem withinBudget_liftLens_roHash {α : Type}
    {b : Budget (roSpec (Dg × Dg) R256)} {c : OracleComp (roSpec (Dg × Dg) R256) α}
    (hw : WithinBudget b c) :
    let liftHash : Lens (roSpec (Dg × Dg) R256)
      (solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool) :=
      Lens.comp roCartesianLens.toLens (Lens.inl _ _)
    WithinBudget (spec := solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
      ⟨fun d => match d with | .inl (.inl ()) => b.perDom () | _ => 0, b.steps⟩
      (c.liftLens liftHash) := by
  induction hw with
  | pure b a => exact .pure _ a
  | @query b dom ask cont hSteps hDom _ ih =>
    cases dom
    dsimp only
    refine WithinBudget.query (spec := solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
      (b := ⟨fun d => match d with | .inl (.inl ()) => b.perDom () | _ => 0, b.steps⟩)
      (.inl (.inl ())) ask _ hSteps hDom (fun y => ?_)
    refine withinBudget_mono (ih y) ⟨fun d => ?_, Nat.le_refl _⟩
    cases d with
    | inl r =>
      cases r with
      | inl u => cases u; unfold Budget.consume; simp
      | inr _ => unfold Budget.consume; simp
    | inr _ => unfold Budget.consume; simp

private theorem withinBudget_map {spec : OracleSpec} {α β : Type} [DecidableEq spec.ι]
    (f : α → β) {b : Budget spec} {c : OracleComp spec α} (hw : WithinBudget b c) :
    WithinBudget b (c.map f) := by
  induction hw with
  | pure b a => exact .pure b (f a)
  | query dom ask _ hSteps hDom _ ih => exact .query dom ask _ hSteps hDom ih

theorem withinBudget_capstoneHaltedEnvComp :
    WithinBudget (spec := solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
      ⟨fun d => match d with | .inl (.inl ()) => capstoneRoBudget | _ => 0, capstoneRoBudget⟩
      capstoneHaltedEnvComp :=
  withinBudget_map _ (withinBudget_liftLens_roHash withinBudget_buildCapstoneRoWorld)

private theorem runHaltedOffChainGame_lift_hash {β : Type}
    (budget : Nat) (world : OracleComp (roSpec (Dg × Dg) R256) β)
    (emit : β → Vault × L2State)
    (ω : Fin ((powCoins R256 budget * powCoins 16 0) * (1 * (1 * 1)))) :
    let cRo := (finProdSplit (finProdSplit ω).1).1
    let lens : Lens (roSpec (Dg × Dg) R256)
        (solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool) :=
      Lens.comp roCartesianLens.toLens (Lens.inl _ _)
    runHaltedOffChainGame (by decide : 0 < 16) 4 AnchorVote Bool 2 2 Bool Bool Bool
      budget 0 capstoneHostHandler ((world.liftLens lens).map emit) ω =
    let (tab, wh) := lazyRoRun r256_pos budget world [] cRo
    (tab, emit wh) := by
  let cRo := (finProdSplit (finProdSplit ω).1).1
  let cFs := (finProdSplit (finProdSplit ω).1).2
  dsimp only [runHaltedOffChainGame, StatefulHandler.sum]
  have hStep : ∀ {α : Type} (c : OracleComp (roSpec (Dg × Dg) R256) α)
      (k : Nat) (tab : RoTable (Dg × Dg) R256) (tape : Fin (powCoins R256 k))
      (stFs : LazyRoState Nat 16) (stRest : Unit × (Unit × Unit))
      (g : α → Vault × L2State),
      let liftHash : Lens (roSpec (Dg × Dg) R256)
        (solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool) :=
        Lens.comp roCartesianLens.toLens (Lens.inl _ _)
      let H_ro := StatefulHandler.sum (lazyRoHandler r256_pos budget)
        (lazyRoHandler (by decide : 0 < 16) 0)
      let H_rest := StatefulHandler.sum (haltedSignHandler 4 AnchorVote Bool)
        (StatefulHandler.sum (haltedKemHandler 2 2 Bool Bool Bool) capstoneHostHandler)
      let H_full := StatefulHandler.sum H_ro H_rest
      let ((stRo', _), out) := H_full.runFrom ((⟨k, tab, tape⟩, stFs), stRest) ((c.liftLens liftHash).map g)
      (stRo'.1.tab, out) =
      let (tab', a) := lazyRoRun r256_pos k c tab tape
      (tab', g a) := by
    intro α c
    induction c with
    | pure a => intros; rfl
    | query u x cont ih =>
      cases u
      intro k tab tape stFs stRest g
      cases k with
      | zero =>
        cases hL : roLookup x tab <;>
          simpa only [OracleComp.liftLens, OracleComp.map, StatefulHandler.runFrom,
            StatefulHandler.sum, lazyRoHandler, lazyRoRun, Lens.comp, roCartesianLens,
            CartesianLens.inl, Lens.inl, hL] using ih _ _ _ _ _ _ g
      | succ k' =>
        cases hL : roLookup x tab <;>
          simpa only [OracleComp.liftLens, OracleComp.map, StatefulHandler.runFrom,
            StatefulHandler.sum, lazyRoHandler, lazyRoRun, Lens.comp, roCartesianLens,
            CartesianLens.inl, Lens.inl, hL] using ih _ _ _ _ _ _ g
  exact hStep world budget [] cRo ⟨0, [], cFs⟩ ((), ((), ())) emit

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
private theorem runHaltedOffChainGame_capstoneEnv_eq
    (ω : Fin ((powCoins R256 capstoneRoBudget * powCoins 16 0) * (1 * (1 * 1)))) :
    let cRo := (finProdSplit (finProdSplit ω).1).1
    runHaltedOffChainGame (by decide : 0 < 16) 4 AnchorVote Bool 2 2 Bool Bool Bool
      capstoneRoBudget 0 capstoneHostHandler capstoneHaltedEnvComp ω =
    let (tab, wh) := lazyRoRun r256_pos capstoneRoBudget buildCapstoneRoWorld [] cRo
    (tab, (mkCapstoneVault wh.preRootMulti, mkCapstoneMultiState wh.cmWallet)) := by
  exact runHaltedOffChainGame_lift_hash capstoneRoBudget buildCapstoneRoWorld
    (fun wh => (mkCapstoneVault wh.preRootMulti, mkCapstoneMultiState wh.cmWallet)) ω

/-- Non-trivial 4-oracle adversary over `solanaSquaredOracleSpec` for Theorem 1 (`safety_and_finality`):
queries `RO` (`2` hash queries + `1` FS challenge query), queries `Sign` (honest seat `0` signs
`vote₀` at `(1, 10, 0)`, seat `1` signs `vote₀`, the corrupt seat `3` signs `vote₀` and `vote₁`),
queries `SvmHost`, and attempts a forged conflicting vote `vote₁` at the same height `(1, 10, 0)`. -/
def capstoneSafetyAdv (pks : Fin 4 → Bool) :
    OracleComp
      (solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
      (SafetyAttempt 4 Bool Nat) := do
  let vote₀ : AnchorVote := ⟨1, 10, 0, ⟨0#64, 0#64, 0#64, 0#64⟩, Dg.zero⟩
  let vote₁ : AnchorVote := ⟨1, 10, 0, ⟨1#64, 0#64, 0#64, 0#64⟩, Dg.zero⟩
  let _ ← OracleComp.queryOne (spec := solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
    (.inl (.inl ())) (Dg.zero, vote₁.inputsRoot)
  let _ ← OracleComp.queryOne (spec := solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
    (.inl (.inr ())) 7
  let _ ← OracleComp.queryOne (spec := solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
    (.inr (.inr (.inr ()))) 42
  let s0Opt ← OracleComp.queryOne (spec := solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
    (.inr (.inl ())) (⟨0, by decide⟩, vote₀)
  let s1Opt ← OracleComp.queryOne (spec := solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
    (.inr (.inl ())) (⟨1, by decide⟩, vote₀)
  let s3Opt ← OracleComp.queryOne (spec := solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
    (.inr (.inl ())) (⟨3, by decide⟩, vote₀)
  let s2₁Opt ← OracleComp.queryOne (spec := solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
    (.inr (.inl ())) (⟨2, by decide⟩, vote₁)
  let s3₁Opt ← OracleComp.queryOne (spec := solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
    (.inr (.inl ())) (⟨3, by decide⟩, vote₁)
  let cert₁ : AnchorCert 4 Bool :=
    ⟨vote₀, [(⟨0, by decide⟩, s0Opt.getD false), (⟨1, by decide⟩, s1Opt.getD false), (⟨3, by decide⟩, s3Opt.getD false)]⟩
  -- Seat 2 signed `vote₁`, the corrupt seat 3 signed `vote₁` as well as `vote₀`, and the adversary
  -- uses `pks 0` to forge seat 0's tag on `vote₁`:
  let cert₂ : AnchorCert 4 Bool :=
    ⟨vote₁, [(⟨0, by decide⟩, !(pks ⟨0, by decide⟩)), (⟨2, by decide⟩, s2₁Opt.getD false), (⟨3, by decide⟩, s3₁Opt.getD false)]⟩
  return ⟨cert₁, cert₂, none⟩

def capstoneSafetyBudget :
    Budget (solanaSquaredOracleSpec Nat 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool) where
  perDom
    | .inl (.inl ())        => 2
    | .inl (.inr ())        => 1
    | .inr (.inl ())        => 5
    | .inr (.inr (.inl ())) => 0
    | .inr (.inr (.inr ())) => 1
  steps := 9

theorem withinBudget_capstoneSafetyAdv (pks : Fin 4 → Bool) :
    WithinBudget capstoneSafetyBudget (capstoneSafetyAdv pks) := by
  refine .query _ _ _ (by decide) (by decide) fun _ =>
    .query _ _ _ (by decide) (by decide) fun _ =>
    .query _ _ _ (by decide) (by decide) fun _ =>
    .query _ _ _ (by decide) (by decide) fun _ =>
    .query _ _ _ (by decide) (by decide) fun _ =>
    .query _ _ _ (by decide) (by decide) fun _ =>
    .query _ _ _ (by decide) (by decide) fun _ =>
    .query _ _ _ (by decide) (by decide) fun _ =>
    .pure _ _

/-- Non-trivial 4-oracle privacy distinguisher over `privacyOracleSpec` for Theorem 3
(`gradual_release_privacy`): queries `1 < 3` allowed threshold share on target slot `0`, opens
non-target slot `1`, queries `2` salted-leaf Random Oracle points, queries `SvmHost`, and tests the
masked envelope + leaf digest. -/
def capstonePrivacyAdv
    (view : PublicSealedView 2 Bool Bool Bool (PublicFsOut UInt64 Nat UInt64) 16) :
    OracleComp (privacyOracleSpec 16 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool) Bool := do
  let _ ← OracleComp.queryOne
    (spec := privacyOracleSpec 16 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
    (.inr (.inr (.inl ()))) (.share ⟨0, by decide⟩)
  let _ ← OracleComp.queryOne
    (spec := privacyOracleSpec 16 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
    (.inr (.inr (.inl ()))) (.openSlot ⟨1, by decide⟩)
  let r0 ← OracleComp.queryOne
    (spec := privacyOracleSpec 16 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
    (.inl ()) (42#64, ⟨0, by decide⟩)
  let r1 ← OracleComp.queryOne
    (spec := privacyOracleSpec 16 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
    (.inl ()) (42#64, ⟨1, by decide⟩)
  let hBit ← OracleComp.queryOne
    (spec := privacyOracleSpec 16 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool)
    (.inr (.inr (.inr ()))) view.zkTranscript.nonce
  let envBit : Bool :=
    match view.ctOpt with
    | some (ct, masked) => xor (xor (view.eks ⟨0, by decide⟩) ct) masked
    | none              => false
  return (envBit || (r0 == view.leafDigest) || (r1 == view.leafDigest)) && hBit

def capstonePrivacyBudget :
    Budget (privacyOracleSpec 16 16 4 AnchorVote Bool 2 2 Bool Bool Bool Nat Bool) where
  perDom
    | .inl ()               => 2
    | .inr (.inl ())        => 0
    | .inr (.inr (.inl ())) => 2
    | .inr (.inr (.inr ())) => 1
  steps := 5

theorem withinBudget_capstonePrivacyAdv
    (view : PublicSealedView 2 Bool Bool Bool (PublicFsOut UInt64 Nat UInt64) 16) :
    WithinBudget capstonePrivacyBudget (capstonePrivacyAdv view) :=
  .query _ _ _ (by decide) (by decide) fun _ =>
  .query _ _ _ (by decide) (by decide) fun _ =>
  .query _ _ _ (by decide) (by decide) fun _ =>
  .query _ _ _ (by decide) (by decide) fun _ =>
  .query _ _ _ (by decide) (by decide) fun _ =>
  .pure _ _

section
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
/-- **Inhabited End-to-End 4-Seat (`f = 1`, Quorum `3`) Capstone World Witness
(`inhabited_solanaSquared_capstone_world`).**
Simultaneously instantiates and discharges all hypotheses of Theorems 1–3 on one concrete 4-seat
(`f = 1`, quorum `3`) settled-batch, shielded-note, Option B `PqQuorumWallet` world over a
whole-key `SolanaSquared` state tree built inside `lazyRoRun` at `2^256` digest cardinality:
1. `¬ Broken capstoneH capstoneQ` + settled 1-action `.tick` `ValidConservingBatch` (multi-asset
   conservation & `Ideal.Run`) + concrete `safety_and_finality` bound;
2. Concrete unilateral frozen-vault L1 exits (`HolderExitsWithinWindow`) and `censorship_and_exit`
   probability bounds under `100%` halted 4-seat committee for Option B `PqQuorumWallet` (`200`
   lamports), shielded note spend (`150` lamports), untaken direct L1 forced deposit (`250`
   lamports), and native Solana account (`100` lamports);
3. Pre-seal 4-seat exposure (`honestExposure = 0 ∧ advShares = 1 < 3`) + concrete
   `gradual_release_privacy` total-variation bound across distinct envelope, `2^192`-coin 3-round
   adaptive `PadCouplingZk` witnesses (`w₁ ≠ w₂`), and salted sparse leaves (`42#64 ≠ 99#64`). -/
theorem inhabited_solanaSquared_capstone_world :
    let H_aux := safetyAuxHandler (capstoneRbrVerifier id).rPos 2 1 capstoneKemHostHandler
    let B_sign := safetyForgeryExtractor (by decide : 0 < 4) capstoneSigScheme capstoneIsCorrupt capstoneSafetyAdv
    let probsOptB := censorshipExitProbs (by decide : 0 < 16) 4 AnchorVote Bool 2 2 Bool Bool Bool
      capstoneNative capstoneVaultAddr capstoneRecipient 200 capstoneRoBudget 0
      capstoneHostHandler capstoneHaltedEnvComp
    let probsNote := censorshipExitProbs (by decide : 0 < 16) 4 AnchorVote Bool 2 2 Bool Bool Bool
      capstoneNative capstoneVaultAddr capstoneRecipient 150 capstoneRoBudget 0
      capstoneHostHandler capstoneHaltedEnvComp
    let sec₁ : SecretSealedInputs Bool ThreeRoundWitness64 :=
      ⟨false, (0x1111_2222_3333_4444, 0x5555_6666_7777_8888, 0x9999_AAAA_BBBB_CCCC), fun _ => 42#64⟩
    let sec₂ : SecretSealedInputs Bool ThreeRoundWitness64 :=
      ⟨true,  (0xCAFE_BABE_DEAD_BEEF, 0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210), fun _ => 99#64⟩
    let stZk₀ : FsState UInt64 Nat UInt64 := ⟨[], [], 0, fun _ => none⟩
    let dReal₁ := sealedViewDist capstoneSymmetricKem 3 2
      (padCouplingView Char2Group.ofUInt64 adaptiveThreeRoundProg64
      adaptiveThreeRoundProg64_fixedWidth stZk₀ threeRoundFinSpace64)
      (by decide : 0 < 16) (by decide : 0 < 16) 2
      capstoneSignHostHandler ⟨0, by decide⟩ false sec₁ capstonePrivacyAdv
    let dSim₂  := sealedViewDist capstoneSymmetricKem 3 2
      (padCouplingView Char2Group.ofUInt64 adaptiveThreeRoundProg64
      adaptiveThreeRoundProg64_fixedWidth stZk₀ threeRoundFinSpace64)
      (by decide : 0 < 16) (by decide : 0 < 16) 2
      capstoneSignHostHandler ⟨0, by decide⟩ true  sec₂ capstonePrivacyAdv
    let stExp : ShareExposureState 4 Bool := ⟨capstoneIsCorrupt, fun _ _ => false⟩
    -- 1. Concrete whole-key world integrity & settled multi-asset conserving batch:
    (¬ Broken capstoneH capstoneQ) ∧
    ValidConservingBatch capstoneH capstoneQ id [] capstoneInst
      (mkCapstoneBatchState capstoneHashes.kHomedBatch capstoneHashes.cmWallet)
      [] [] 1#64 capstoneHashes.postRootBatch ∧
    -- 2. Theorem 1 (`safety_and_finality`) bound on the 4-seat committee:
    QProb.le
      (badSafetyProb capstoneSigScheme capstoneIsCorrupt 3 capstoneBatchContext (capstoneRbrVerifier id) 2 1
        capstoneKemHostHandler capstoneSafetyAdv)
      (QProb.add
        (QProb.add ⟨2 * 2, R256, r256_pos⟩ (QProbAux.scaleNat 1 ⟨1, 16, by decide⟩))
        (QProbAux.scaleNat 4 (reducedSingleEufCmaForgeProb (by decide : 0 < 4)
          capstoneSigScheme (seatPlace capstoneIsCorrupt) H_aux B_sign))) ∧
    -- 3. Theorem 2 (`censorship_and_exit`) bounds + deterministic exits for Option B wallet & shielded note:
    HolderExitsWithinWindow capstoneH capstoneQ capstoneNative capstoneVaultAddr
      (mkCapstoneVault capstoneHashes.preRootMulti) capstoneRecipient 200 ∧
    HolderExitsWithinWindow capstoneH capstoneQ capstoneNative capstoneVaultAddr
      (mkCapstoneVault capstoneHashes.preRootMulti) capstoneRecipient 150 ∧
    QProb.le probsOptB.2 ⟨capstoneRoBudget * capstoneRoBudget, R256, r256_pos⟩ ∧
    QProb.le QProbAux.one (QProb.add probsOptB.1 ⟨capstoneRoBudget * capstoneRoBudget, R256, r256_pos⟩) ∧
    QProb.le probsNote.2 ⟨capstoneRoBudget * capstoneRoBudget, R256, r256_pos⟩ ∧
    QProb.le QProbAux.one (QProb.add probsNote.1 ⟨capstoneRoBudget * capstoneRoBudget, R256, r256_pos⟩) ∧
    -- 4. Theorem 3 (`gradual_release_privacy`) + pre-seal 4-seat exposure (`f + e = 1 < 3`):
    stExp.honestExposure true = 0 ∧
    stExp.advShares true < 3 ∧
    (∃ wTail₁,
      let B_kem₁ := privacyKemAdversaryAt capstoneSymmetricKem
        (padCouplingView Char2Group.ofUInt64 adaptiveThreeRoundProg64
      adaptiveThreeRoundProg64_fixedWidth stZk₀ threeRoundFinSpace64)
        (by decide : 0 < 16) 2
        capstoneSignHostHandler ⟨0, by decide⟩ sec₁ capstonePrivacyAdv wTail₁
      QProb.le (SampleDist.tv dReal₁ dSim₂)
        (QProb.add (multiKemReleaseAdv capstoneSymmetricKem.toKemScheme 3 2 B_kem₁)
                   ⟨2, 16, by decide⟩) ∧
      QProb.le (SampleDist.tv dReal₁ dSim₂)
        (QProb.add (QProbAux.scaleNat 2 (reducedSingleKemCcaAdv (by decide : 0 < 2)
          capstoneSymmetricKem.toKemScheme 3 2 B_kem₁))
                   ⟨2, 16, by decide⟩)) := by
  intro H_aux B_sign probsOptB probsNote sec₁ sec₂ stZk₀ dReal₁ dSim₂ stExp
  have hInvTape := buildCapstoneRoWorld_all_invariants
    (ascendingRoTape capstoneRoBudget 1 capstone_tape_fits)
  obtain ⟨hReach, hUnder, ⟨hWitOptB⟩, ⟨hWitNote⟩, _, _, hHomedB, hStInB, hRtInB, hPreBEq, hClosedB⟩ :=
    hInvTape
  change Reached capstoneH capstoneQ capstoneNative capstoneVaultAddr
    (mkCapstoneVault capstoneHashes.preRootMulti) at hReach
  change Under capstoneH capstoneQ (mkCapstoneVault capstoneHashes.preRootMulti)
    (mkCapstoneMultiState capstoneHashes.cmWallet) at hUnder
  have hClosedB' : ClosedStep capstoneH capstoneQ id
      (rootOf capstoneH (mkCapstoneBatchState capstoneHashes.kHomedBatch capstoneHashes.cmWallet))
      capstoneInst capstoneHashes.postRootBatch
      (1#64 :: (Dg.zero.words ++ ((chain capstoneH (inBlocks [])).words ++ (chain capstoneH (outBlocks [])).words))) := by
    change capstoneHashes.preRootBatch = rootOf capstoneH
      (mkCapstoneBatchState capstoneHashes.kHomedBatch capstoneHashes.cmWallet) at hPreBEq
    rw [← hPreBEq]
    exact hClosedB
  have hValidBatch : ValidConservingBatch capstoneH capstoneQ id [] capstoneInst
      (mkCapstoneBatchState capstoneHashes.kHomedBatch capstoneHashes.cmWallet)
      [] [] 1#64 capstoneHashes.postRootBatch := by
    rcases closedStep_imp_validConservingBatch_or_broken capstoneH capstoneQ id [] capstoneInst
      (mkCapstoneBatchState capstoneHashes.kHomedBatch capstoneHashes.cmWallet)
      [] [] 1#64 capstoneHashes.postRootBatch
      (good_mkCapstoneBatchState _ _) hHomedB hStInB hRtInB
      (fun _ h => nomatch h) trivial trivial hClosedB' with hBr | hOk
    · exact absurd hBr capstone_not_broken
    · exact hOk
  -- Theorem 1 instantiation:
  have hThm1 := safety_and_finality (by decide : 0 < 4) capstoneSigScheme capstoneIsCorrupt 1 3
    (by decide) (by decide) capstoneBatchContext (capstoneRbrVerifier id) 2 1
    capstoneKemHostHandler capstoneSafetyBudget (Nat.le_refl 2) (Nat.le_refl 1)
    capstoneSafetyAdv withinBudget_capstoneSafetyAdv
  -- Theorem 2 instantiations (Option B `PqQuorumWallet` + shielded note spend):
  have hExitOptB := unilateral_l1_exit_of_not_broken capstone_not_broken hReach hUnder hWitOptB
  have hExitNote := unilateral_l1_exit_of_not_broken capstone_not_broken hReach hUnder hWitNote
  have hThm2OptB := censorship_and_exit (by decide : 0 < 16) 4 AnchorVote Bool 2 2 Bool Bool Bool
    capstoneNative PanZk.Bushel.PqQuorumWallet.toyChecks capstoneWalletBookKey capstoneVaultAddr
    capstoneRecipient 200 capstoneRoBudget 0 capstoneHostHandler
    ⟨fun d => match d with | .inl (.inl ()) => capstoneRoBudget | _ => 0, capstoneRoBudget⟩
    (Nat.le_refl _) capstoneHaltedEnvComp withinBudget_capstoneHaltedEnvComp
    (fun ω => by
      rw [runHaltedOffChainGame_capstoneEnv_eq ω]
      have hAll := buildCapstoneRoWorld_all_invariants (finProdSplit (finProdSplit ω).1).1
      exact ⟨hAll.1, hAll.2.1, hAll.2.2.1⟩)
  have hThm2Note := censorship_and_exit (by decide : 0 < 16) 4 AnchorVote Bool 2 2 Bool Bool Bool
    capstoneNative PanZk.Bushel.PqQuorumWallet.toyChecks capstoneWalletBookKey capstoneVaultAddr
    capstoneRecipient 150 capstoneRoBudget 0 capstoneHostHandler
    ⟨fun d => match d with | .inl (.inl ()) => capstoneRoBudget | _ => 0, capstoneRoBudget⟩
    (Nat.le_refl _) capstoneHaltedEnvComp withinBudget_capstoneHaltedEnvComp
    (fun ω => by
      rw [runHaltedOffChainGame_capstoneEnv_eq ω]
      have hAll := buildCapstoneRoWorld_all_invariants (finProdSplit (finProdSplit ω).1).1
      exact ⟨hAll.1, hAll.2.1, hAll.2.2.2.1⟩)
  -- Theorem 3 instantiation + pre-seal exposure:
  have hExpFlow := preSeal_exposure_and_ambient_flow_bound
    stExp (fun (_ : Fin 4) => (none : Option Bool)) (fun b s => b == s) 1 3
    (by decide) (by decide)
    (fun _ _ _ _ _ _ h1 _ => nomatch h1)
    (fun _ _ _ hp => nomatch hp)
    true (fun _ _ _ hd => nomatch hd)
    4 (fun xs => xs.headD 0 == 2) (t := [1, 2]) (t' := [2, 1]) rfl
  obtain ⟨wTail₁, _, hPrivMain, hPrivSingle, _⟩ :=
    gradual_release_privacy (by decide : 0 < 2) (by decide : 0 < 3)
      (by decide : 0 < 16) (by decide : 0 < 16)
      capstoneSymmetricKem 2 2
      (padCouplingView Char2Group.ofUInt64 adaptiveThreeRoundProg64
      adaptiveThreeRoundProg64_fixedWidth stZk₀ threeRoundFinSpace64)
      capstoneSignHostHandler ⟨0, by decide⟩ sec₁ sec₂ trivial trivial
      capstonePrivacyBudget (Nat.le_refl 2) capstonePrivacyAdv withinBudget_capstonePrivacyAdv
  exact ⟨capstone_not_broken, hValidBatch, hThm1, hExitOptB, hExitNote,
    hThm2OptB.1, hThm2OptB.2, hThm2Note.1, hThm2Note.2,
    hExpFlow.1, hExpFlow.2.1, ⟨wTail₁, hPrivMain, hPrivSingle⟩⟩

/-! ### Four `#tooth` Mutation Necessity Gates -/

/-- Mutated committee signing handler that replays `WriteThenSign` across restarts/forks without
checking whether a conflicting digest was already signed at `(run, seq, round)`. -/
def runVolatileReplaySign {KCoins N_seats : Nat} {PK SK Msg Sig α : Type}
    (S : SigScheme KCoins PK SK Msg Sig) (sks : Fin N_seats → SK) :
    (Fin N_seats → List Msg) → OracleComp (multiSignSpec N_seats Msg Sig) α →
    (Fin N_seats → List Msg) × α
  | asked, .pure out => (asked, out)
  | asked, .query () (j, m) cont =>
    let asked' : Fin N_seats → List Msg := fun i => if i = j then m :: asked j else asked i
    runVolatileReplaySign S sks asked' (cont (some (S.sign (sks j) m)))

/-- **Mutation Gate 1 (`tooth_without_signsOnce_zero_forgery_equivocation`):**
1. The real compiled `HonestCoresC.decideSignsOnce` deterministically refuses (`code = 0`) a second
   conflicting anchor digest `cand₂ ≠ cand₁` at the same `(run, height, round)` place;
2. Replacing `decideSignsOnce` with `runVolatileReplaySign` (permitting `WriteThenSign` across
   restarts/forks) allows an `OracleComp` adversary on the 4-seat (`f = 1`, quorum `3`) committee
   to finalize two conflicting quorum-`3` anchor certificates at sequence height `7` with
   probability `1`, while every signature in both certificates was legitimately queried (`0`
   `EUF-CMA` signature forgery wins!). -/
#tooth tooth_without_signsOnce_zero_forgery_equivocation :
    let cand₁ : PanZk.Zkvm.HonestCoresCSound.WalEntry := ⟨1, 7, 0, ⟨0#64, 0#64, 0#64, 0#64⟩⟩
    let cand₂ : PanZk.Zkvm.HonestCoresCSound.WalEntry := ⟨1, 7, 0, ⟨1#64, 0#64, 0#64, 0#64⟩⟩
    let vote₁ : AnchorVote := ⟨1, 7, 0, ⟨0#64, 0#64, 0#64, 0#64⟩, Dg.zero⟩
    let vote₂ : AnchorVote := ⟨1, 7, 0, ⟨1#64, 0#64, 0#64, 0#64⟩, Dg.zero⟩
    let adv : OracleComp (multiSignSpec 4 AnchorVote Bool) (AnchorCert 4 Bool × AnchorCert 4 Bool) := do
      let s0a ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨0, by decide⟩, vote₁)
      let s1a ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨1, by decide⟩, vote₁)
      let s2a ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨2, by decide⟩, vote₁)
      let s0b ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨0, by decide⟩, vote₂)
      let s1b ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨1, by decide⟩, vote₂)
      let s2b ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨2, by decide⟩, vote₂)
      let c₁ : AnchorCert 4 Bool :=
        ⟨vote₁, [(⟨0, by decide⟩, s0a.getD false), (⟨1, by decide⟩, s1a.getD false), (⟨2, by decide⟩, s2a.getD false)]⟩
      let c₂ : AnchorCert 4 Bool :=
        ⟨vote₂, [(⟨0, by decide⟩, s0b.getD false), (⟨1, by decide⟩, s1b.getD false), (⟨2, by decide⟩, s2b.getD false)]⟩
      return (c₁, c₂)
    PanZk.Zkvm.HonestCoresC.decideSignsOnce
      (PanZk.Zkvm.HonestCoresCSound.Out (PanZk.Zkvm.HonestCoresCSound.encSignsOnce 0 cand₂ [cand₁])) = 0 ∧
    (∀ kTuple : Fin (powCoins 2 4),
      let pks := fun j => (capstoneSigScheme.keygen (tupleGet kTuple j)).1
      let sks := fun j => (capstoneSigScheme.keygen (tupleGet kTuple j)).2
      let (asked, (c₁, c₂)) := runVolatileReplaySign capstoneSigScheme sks (fun _ => []) adv
      verifyAnchorCert capstoneSigScheme pks 3 c₁ = true ∧
      verifyAnchorCert capstoneSigScheme pks 3 c₂ = true ∧
      c₁.vote.place = c₂.vote.place ∧
      c₁.vote ≠ c₂.vote ∧
      (∀ p ∈ c₁.sigs, isSingleForged capstoneSigScheme (pks p.1) (asked p.1, (c₁.vote, p.2)) = false) ∧
      (∀ p ∈ c₂.sigs, isSingleForged capstoneSigScheme (pks p.1) (asked p.1, (c₂.vote, p.2)) = false)) := by
  dsimp only
  have hRefuse :
      PanZk.Zkvm.HonestCoresC.decideSignsOnce
        (PanZk.Zkvm.HonestCoresCSound.Out
          (PanZk.Zkvm.HonestCoresCSound.encSignsOnce 0
            ⟨1, 7, 0, ⟨1#64, 0#64, 0#64, 0#64⟩⟩
            [⟨1, 7, 0, ⟨0#64, 0#64, 0#64, 0#64⟩⟩])) = 0 := by
    rw [PanZk.Zkvm.HonestCoresCSound.decideSignsOnce_eq_model 0 _ _
      (by decide) (by decide) (by decide) (by decide)
      (fun e he => by rcases List.mem_cons.mp he with rfl | h; exact ⟨by decide, by decide, by decide⟩; nomatch h)
      (by decide)]
    decide
  exact ⟨hRefuse, by decide⟩

/-- **Mutation Gate 1b (`tooth_quorum_bound_is_needed`):**
With two corrupt seats of four and quorum `3`, `N_seats + f = 2 * quorum_k`: one short of the bound
`safety_and_finality` asks. The game's own signing handler (`multiSignsOnceHandler`) then gives two
conflicting quorum certificates at one place for every choice of keys. The honest seats `0` and `1`
each sign one vote and hold one entry; the corrupt seats `2` and `3` sign both votes; every
signature in both certificates is one its seat's log holds, so nothing was forged. -/
#tooth tooth_quorum_bound_is_needed :
    let twoCorrupt : Fin 4 → Bool := fun v => decide (2 ≤ v.val)
    let vote₁ : AnchorVote := ⟨1, 7, 0, ⟨0#64, 0#64, 0#64, 0#64⟩, Dg.zero⟩
    let vote₂ : AnchorVote := ⟨1, 7, 0, ⟨1#64, 0#64, 0#64, 0#64⟩, Dg.zero⟩
    let adv : OracleComp (multiSignSpec 4 AnchorVote Bool) (AnchorCert 4 Bool × AnchorCert 4 Bool) := do
      let s0 ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨0, by decide⟩, vote₁)
      let s1 ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨1, by decide⟩, vote₂)
      let s2a ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨2, by decide⟩, vote₁)
      let s2b ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨2, by decide⟩, vote₂)
      let s3a ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨3, by decide⟩, vote₁)
      let s3b ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨3, by decide⟩, vote₂)
      let c₁ : AnchorCert 4 Bool :=
        ⟨vote₁, [(⟨0, by decide⟩, s0.getD false), (⟨2, by decide⟩, s2a.getD false), (⟨3, by decide⟩, s3a.getD false)]⟩
      let c₂ : AnchorCert 4 Bool :=
        ⟨vote₂, [(⟨1, by decide⟩, s1.getD false), (⟨2, by decide⟩, s2b.getD false), (⟨3, by decide⟩, s3b.getD false)]⟩
      return (c₁, c₂)
    countBadFin 4 twoCorrupt = 2 ∧
    4 + 2 = 2 * 3 ∧
    (∀ kTuple : Fin (powCoins 2 4),
      let pks := fun j => (capstoneSigScheme.keygen (tupleGet kTuple j)).1
      let sks := fun j => (capstoneSigScheme.keygen (tupleGet kTuple j)).2
      let ((_, recs), (c₁, c₂)) :=
        (multiSignsOnceHandler (N_seats := 4) capstoneSigScheme twoCorrupt).runFrom (sks, fun _ => []) adv
      verifyAnchorCert capstoneSigScheme pks 3 c₁ = true ∧
      verifyAnchorCert capstoneSigScheme pks 3 c₂ = true ∧
      c₁.vote.place = c₂.vote.place ∧
      c₁.vote ≠ c₂.vote ∧
      (∀ p ∈ c₁.sigs,
        isMultiForged capstoneSigScheme (seatPlace twoCorrupt) pks (recs, (p.1, c₁.vote, p.2)) = false) ∧
      (∀ p ∈ c₂.sigs,
        isMultiForged capstoneSigScheme (seatPlace twoCorrupt) pks (recs, (p.1, c₂.vote, p.2)) = false) ∧
      (recs ⟨0, by decide⟩).length = 1 ∧
      (recs ⟨1, by decide⟩).length = 1) := by
  decide

/-- Mutated KEM release game permitting threshold share reconstruction (`dk` recovery) *before*
anchor commit / challenge seal! -/
def runPrematureKemRelease (ek dk : Bool) (eCoin : Fin 2) (envPayload : Bool) :
    OracleComp (OracleSpec.single Bool (Bool × Bool)) Bool → Bool
  | .pure bit => bit
  | .query () _ cont =>
    let (ct, realK) := capstoneSymmetricKem.encap ek eCoin
    let masked := capstoneSymmetricKem.keyGroup.add envPayload realK
    -- Premature share release leaks `dk` before anchor commit, so the adversary decapsulates `ct`!
    let leakedKey := capstoneSymmetricKem.decap dk ct
    runPrematureKemRelease ek dk eCoin envPayload (cont (masked, leakedKey))

/-- **Mutation Gate 2 (`tooth_premature_kemRelease_breaks_privacy`):**
Allowing `KemRelease` threshold reconstruction before anchor seal collapses `gradual_release_privacy`
from `Adv_KEM + q_RO / |Salt|` to **exact total-variation distance `1`** (`num = den`), even at
`q_RO = 0` Random Oracle queries! -/
#tooth tooth_premature_kemRelease_breaks_privacy :
    let adv : OracleComp (OracleSpec.single Bool (Bool × Bool)) Bool := do
      let (masked, leakedKey) ← OracleComp.queryOne (spec := OracleSpec.single Bool (Bool × Bool)) () true
      return xor masked leakedKey
    let dist (envPayload : Bool) : SampleDist Bool :=
      ⟨4, by decide, fun ω =>
        let (kCoin, eCoin) := finProdSplit (n₁ := 2) (n₂ := 2) ω
        let (ek, dk) := capstoneSymmetricKem.keygen kCoin
        runPrematureKemRelease ek dk eCoin envPayload adv⟩
    let d₀ := dist false
    let d₁ := dist true
    (∀ ω, d₀.sample ω = false) ∧
    (∀ ω, d₁.sample ω = true) ∧
    (SampleDist.tv d₀ d₁).num = (SampleDist.tv d₀ d₁).den ∧
    QProb.le QProbAux.one (SampleDist.tv d₀ d₁) := by
  dsimp only [QProb.le]
  decide

/-- Mutated L1 vault transition relation disabling direct L1 frozen-vault exits (`reclaim`, `escape`,
`leave`, `note`, `home`, `below` omitted) and requiring an active 3-of-4 committee quorum certificate
to settle batches. -/
inductive MovesWithoutDirectL1Exit (pks : Fin 4 → Bool) :
    Vault → List (Dg × Nat) → Vault → Prop where
  | deposit (v : Vault) (back : Dg) (n : Nat) (live : v.frozen = false) :
      MovesWithoutDirectL1Exit pks v []
        { v with deposits := v.deposits ++ [(back, n)], lamports := v.lamports + n }
  | settleWithCommittee (v : Vault) (cert : AnchorCert 4 Bool)
      (inbox' : Nat) (es : List (Dg × Nat)) (root' : Dg) (now : Nat)
      (live : v.frozen = false)
      (certified : verifyAnchorCert capstoneSigScheme pks 3 cert = true) :
      MovesWithoutDirectL1Exit pks v []
        { v with inbox := inbox', exits := v.exits ++ es, root := root', settledAt := now }
  | claim (v : Vault) (i : Nat) (to : Dg) (n : Nat)
      (is : v.exits[i]? = some (to, n)) (fresh : i ∉ v.claimed) (rich : n ≤ v.lamports) :
      MovesWithoutDirectL1Exit pks v [(to, n)]
        { v with claimed := i :: v.claimed, lamports := v.lamports - n }
  | windOut (v : Vault) (live : v.frozen = false) :
      MovesWithoutDirectL1Exit pks v [] { v with frozen := true }

/-- **Mutation Gate 3 (`tooth_omitted_direct_l1_exit_breaks_censorship`):**
Disabling direct L1 frozen-vault exits (`MovesWithoutDirectL1Exit`) allows a halted committee
(`haltedSignHandler 4 AnchorVote Bool`, returning `none` on all signing queries) to lock holder
funds permanently on our funded settled vault `v₀ = mkCapstoneVault Dg.zero` (`1250` lamports locked,
`0` positive payouts reachable, `Pr[Exit] = 0`). -/
#tooth tooth_omitted_direct_l1_exit_breaks_censorship :
    let v₀ : Vault := mkCapstoneVault Dg.zero
    let haltedAttempt : OracleComp (multiSignSpec 4 AnchorVote Bool) (Option (AnchorCert 4 Bool)) := do
      let vote : AnchorVote := ⟨1, 11, 0, Dg.zero, Dg.zero⟩
      let s0 ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨0, by decide⟩, vote)
      let s1 ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨1, by decide⟩, vote)
      let s2 ← OracleComp.queryOne (spec := multiSignSpec 4 AnchorVote Bool) () (⟨2, by decide⟩, vote)
      match s0, s1, s2 with
      | some a, some b, some c =>
        return some ⟨vote, [(⟨0, by decide⟩, a), (⟨1, by decide⟩, b), (⟨2, by decide⟩, c)]⟩
      | _, _, _ => return none
    let H_halt := haltedSignHandler 4 AnchorVote Bool
    let exitProb : QProb :=
      ⟨countBadFin H_halt.coins (fun ω =>
        ((H_halt.runFrom (H_halt.init ω) haltedAttempt).2).isSome),
       H_halt.coins, H_halt.coinsPos⟩
    0 < v₀.lamports ∧
    exitProb.num = 0 ∧
    MovesWithoutDirectL1Exit (fun _ => false) v₀ [] { v₀ with frozen := true } ∧
    (∀ (pks : Fin 4 → Bool) (ps : List (Dg × Nat)) (v' : Vault),
      (∀ cert, ¬ (verifyAnchorCert capstoneSigScheme pks 3 cert = true)) →
      MovesWithoutDirectL1Exit pks v₀ ps v' →
      ps = [] ∧ v'.exits = []) := by
  refine ⟨by decide, by decide, .windOut _ rfl, ?_⟩
  intro pks ps v' hNoCert hMv
  cases hMv with
  | deposit => exact ⟨rfl, rfl⟩
  | settleWithCommittee cert _ _ _ _ _ hCert => exact absurd hCert (hNoCert cert)
  | claim i _ _ hIs => simp [mkCapstoneVault] at hIs
  | windOut => exact ⟨rfl, rfl⟩

end

end PanZk.Zkvm.SolanaSquaredSecurityCapstone

#assert_std_axioms
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.r256_pos
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.fin256OfDg_dgOfFin256
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.dgOfFin256_fin256OfDg
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.dgOfFin256_inj
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.dgOfFin256_eq_zero_iff
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.broken_compOfRoTable_imp_roBad
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.lazyRo_broken_count_le_sq
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.lazyRoHandler_runFrom_eq
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.withinBudget_sliceRight
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.runFrom_sum_eq_sliceRight
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.withinBudget_sliceLeft
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.runFrom_sum_eq_sliceLeft
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.honestCoresC_and_nodeLog_wal_sound
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.walWrite_singleton_onePerPlace
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.walWrite_preserves_onePerPlace
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.walOnePerPlace_no_conflict
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.seatPlace_honest_same
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.seatPlace_corrupt_inj
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.quorum_intersection_honest_seat
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.extractForgedFromCerts_isMultiForged
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.closedStep_imp_validConservingBatch_or_broken
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.qprob_le_of_count_mul
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.safety_and_finality
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.direct_l1_envelope_position_free
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.direct_l1_window_envelope_copied_void
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.unilateral_l1_exit_of_not_broken
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.censorship_and_exit
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.saltedLeaf_lazyRo_tv_le
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.gradual_release_privacy
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.gradual_release_privacy_uniformWhole
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.preSeal_exposure_and_ambient_flow_bound
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.capstone_runsHere
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.withinBudget_buildCapstoneRoWorld
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.buildCapstoneRoWorld_all_invariants
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.capstone_not_broken
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.withinBudget_capstoneHaltedEnvComp
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.withinBudget_capstoneSafetyAdv
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.withinBudget_capstonePrivacyAdv
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.inhabited_solanaSquared_capstone_world
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.tooth_without_signsOnce_zero_forgery_equivocation
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.tooth_quorum_bound_is_needed
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.tooth_premature_kemRelease_breaks_privacy
  PanZk.Zkvm.SolanaSquaredSecurityCapstone.tooth_omitted_direct_l1_exit_breaks_censorship
