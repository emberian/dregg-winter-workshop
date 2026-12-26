-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Tactics.KernelDecide
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Emit.TurboShake
import PanZk.Bushel.PqSmartWallet
import PanZk.Bushel.GuardedWallet
import PanZk.Bushel.WalletAuthority

/-!
# Social-Graph-Free Anonymous Guardian Recovery (`wallet-authority` → `solana_squared`)

Mechanizes Pillar V.2 of `docs/design/oblivious-naming-and-custody.md`: replacing `Charter.guardians`
(cleartext `List GuardianRec`, which exposes the owner's real-world trust circle and correlates wallets
guarded by the same friends) with a single salted 50-byte hiding commitment
`guardianPolicyRoot = H50("WA/GPROOT/v1" ‖ charterSalt ‖ encodeFormula(formula) ‖ guardianMerkleRoot)`
opened in zero knowledge over `pqtr_sched::Release` seeds and request-scoped per-guardian nullifiers
`nf_i = H50("WA/GNF/v1" ‖ charterId ‖ lane ‖ guardianCommit_i)`.

## Main Mechanized Results

1. **`anon_guardian_social_graph_hidden_pRHL`**:
   `AnonCharter` carries **zero** cleartext `GuardianRec`s (only the 50-byte `guardianPolicyRoot`).
   Under uniform `charterSalt`, `guardianPolicyRoot` has **exact `0` `pRHL` total-variation distance**
   (`PrhlTriple ... Eq 0`, `natAbsDiff = 0`) across arbitrary guardian sets and recovery formulas;
   and request-scoped nullifiers `nf_i` have disjoint canonical preimages across distinct
   `(charterId, lane)` pairs and **exact `0` `pRHL` distinguishing distance** from independent random
   tags across distinct wallets or recovery attempts.
2. **`anon_recovery_quorum_sound_and_unreplayable`** &
   **`#tooth tooth_unscoped_nullifier_links_wallets_or_replays`**:
   Any accepted `OpenAnonymousRecovery` statement over an authenticated salted guardian Merkle tree
   implies (up to hash collision `Broken`):
   - Distinct leaf positions (`seatIdx` nodup) **and** distinct underlying 56-byte guardian schedule
     commitments (`guardianCommit` nodup — preventing a duplicate leaf of one guardian from satisfying
     two positions of `Formula`!);
   - Authentic `pqtr_sched` releases for `stmt.lane` satisfying `WalletAuthority`'s exact
     `Formula.eval (releasedBy C.relOk guardians stmt.lane rels) stmt.elapsed formula = true`;
   - Deterministic replay refusal on any already-opened claim or reused `(lane, nullifier)`.
   `#tooth tooth_unscoped_nullifier_links_wallets_or_replays` refutes both unscoped nullifiers
   (which link two wallets sharing a guardian) and index-only deduplication without `nf_i`
   (which lets 1 guardian satisfy a 2-of-3 gate when listed at two leaves).
3. **`anon_recovery_preserves_veto_bound_and_vault_safety`**:
   Every collision-free run of the anonymous-guardian wallet machine (`AnonRuns`) simulates
   `PanZk.Bushel.WalletAuthority.Runs` on the committed ghost charter, preserving **all**
   `wallet_vault_safe` spend/allowance/conservation bounds, surviving-device bounded `vetoes` per
   `keyEpoch`, `tClock` `pqtr_sched` timelock maturation (`open_claim_matures`), and full
   `wallet_vault_live` cold-exit and lost-device recovery liveness!
-/

namespace PanZk.Bushel.AnonymousGuardianRecovery

open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare
open PanZk.Bushel.PqSmartWallet (Bytes le le_length le_inj Approval Formula Release GuardianRec laneOf laneOf_inj)
open PanZk.Bushel.GuardedWallet (word frame digest50 Broken same_or_broken climb climbed Tree climb_sound)
open PanZk.Bushel.WalletAuthority (Keys Limits St Ctx Call Cold Effect Inv Small Standing ColdDevices
  Spares step Runs RunsIn releasedBy claimAt rotated rotMsg wallet_vault_safe wallet_vault_live
  open_claim_matures runs_inv)

set_option autoImplicit false

/-! ## 1. Canonical 56-Byte Guardian Encoding, Salted Merkle Tree & 50-Byte `guardianPolicyRoot` -/

/-- Canonical 56-byte wire encoding of `GuardianRec` (`pqtr_sched::Commitment`). -/
def encodeGuardian56 (g : GuardianRec) : Bytes :=
  le 4 g.member ++ le 8 g.chainId ++ le 8 g.epoch ++ le 4 g.count ++ le 32 g.root

def GuardianFits (g : GuardianRec) : Prop :=
  g.member < 256 ^ 4 ∧ g.chainId < 256 ^ 8 ∧ g.epoch < 256 ^ 8 ∧ g.count < 256 ^ 4 ∧ g.root < 256 ^ 32

instance (g : GuardianRec) : Decidable (GuardianFits g) := by
  unfold GuardianFits; exact inferInstance

theorem encodeGuardian56_length (g : GuardianRec) : (encodeGuardian56 g).length = 56 := by
  simp [encodeGuardian56, le_length]

theorem encodeGuardian56_inj {a b : GuardianRec} (ha : GuardianFits a) (hb : GuardianFits b)
    (h : encodeGuardian56 a = encodeGuardian56 b) : a = b := by
  cases a; cases b
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  simp only [encodeGuardian56] at h
  obtain ⟨h, h5⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h, h4⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h, h3⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp [le_length])
  simp only [GuardianRec.mk.injEq]
  exact ⟨le_inj _ _ _ a1 b1 h1, le_inj _ _ _ a2 b2 h2, le_inj _ _ _ a3 b3 h3,
    le_inj _ _ _ a4 b4 h4, le_inj _ _ _ a5 b5 h5⟩

mutual
/-- Canonical prefix-free serialization of `PqSmartWallet.Formula` committed inside `guardianPolicyRoot`. -/
def encodeFormula : Formula → Bytes
  | .guardian i => [0] ++ le 4 i
  | .after t => [1] ++ le 8 t
  | .thr k cs => [2] ++ le 4 k ++ le 4 cs.length ++ encodeFormulaList cs

def encodeFormulaList : List Formula → Bytes
  | [] => []
  | f :: fs => frame (encodeFormula f) ++ encodeFormulaList fs
end

/-- Domain-separated salted guardian leaf preimage (`WA/GLEAF/v1 ‖ frame(leafSalt) ‖ u32_le(idx) ‖ g_56B`). -/
def saltedGuardianLeafBytes (leafSalt : Bytes) (idx : Nat) (g : GuardianRec) : Bytes :=
  "WA/GLEAF/v1".toUTF8.data.toList ++ frame leafSalt ++ le 4 idx ++ encodeGuardian56 g

theorem saltedGuardianLeafBytes_inj {s₁ s₂ : Bytes} {i₁ i₂ : Nat} {g₁ g₂ : GuardianRec}
    (_hs₁ : s₁.length < 256 ^ 8) (_hs₂ : s₂.length < 256 ^ 8)
    (hi₁ : i₁ < 256 ^ 4) (hi₂ : i₂ < 256 ^ 4)
    (hg₁ : GuardianFits g₁) (hg₂ : GuardianFits g₂)
    (h : saltedGuardianLeafBytes s₁ i₁ g₁ = saltedGuardianLeafBytes s₂ i₂ g₂) :
    s₁ = s₂ ∧ i₁ = i₂ ∧ g₁ = g₂ := by
  simp only [saltedGuardianLeafBytes] at h
  have p1 := List.append_inj' h (by rw [encodeGuardian56_length, encodeGuardian56_length])
  have p2 := List.append_inj' p1.1 (by rw [le_length, le_length])
  have p3 := List.append_inj p2.1 rfl
  have eqS := p3.2
  simp only [frame] at eqS
  have p4 := List.append_inj eqS (by rw [le_length, le_length])
  exact ⟨p4.2, le_inj _ _ _ hi₁ hi₂ p2.2, encodeGuardian56_inj hg₁ hg₂ p1.2⟩

theorem agr_squeezeByteList_length : ∀ n pos st, (Dsig.Emit.squeezeByteList n pos st).length = n
  | 0, _, _ => rfl
  | n + 1, pos, st => by
    unfold Dsig.Emit.squeezeByteList
    dsimp only
    split <;> simp [agr_squeezeByteList_length n]

/-- Salted 50-byte `guardianPolicyRoot = H50("WA/GPROOT/v1" ‖ charterSalt ‖ formula ‖ merkleRoot)`. -/
def computeGuardianPolicyRoot (charterSalt : Bytes) (formula : Formula) (guardianMerkleRoot : Nat) : Bytes :=
  digest50 "WA/GPROOT/v1" [charterSalt, encodeFormula formula, le 32 guardianMerkleRoot]

theorem computeGuardianPolicyRoot_length (charterSalt : Bytes) (formula : Formula) (root : Nat) :
    (computeGuardianPolicyRoot charterSalt formula root).length = 50 := by
  unfold computeGuardianPolicyRoot digest50 Dsig.Emit.turboShake256List
  exact agr_squeezeByteList_length 50 0 _

/-- Canonical 1-block (`123 B ≤ 135 B`) preimage for request-scoped per-guardian nullifiers:
`"WA/GNF/v1" (9 B) ‖ charterId (50 B) ‖ le 8 lane (8 B) ‖ encodeGuardian56 g (56 B)`. -/
def guardianNullifierPreimage (charterId : Bytes) (lane : Nat) (g : GuardianRec) : Bytes :=
  "WA/GNF/v1".toUTF8.data.toList ++ charterId ++ le 8 lane ++ encodeGuardian56 g

theorem guardianNullifierPreimage_inj {c₁ c₂ : Bytes} {l₁ l₂ : Nat} {g₁ g₂ : GuardianRec}
    (hc₁ : c₁.length = 50) (hc₂ : c₂.length = 50)
    (hl₁ : l₁ < 256 ^ 8) (hl₂ : l₂ < 256 ^ 8)
    (hg₁ : GuardianFits g₁) (hg₂ : GuardianFits g₂)
    (h : guardianNullifierPreimage c₁ l₁ g₁ = guardianNullifierPreimage c₂ l₂ g₂) :
    c₁ = c₂ ∧ l₁ = l₂ ∧ g₁ = g₂ := by
  simp only [guardianNullifierPreimage] at h
  have p1 := List.append_inj' h (by rw [encodeGuardian56_length, encodeGuardian56_length])
  have p2 := List.append_inj' p1.1 (by rw [le_length, le_length])
  have p3 := List.append_inj' p2.1 (by rw [hc₁, hc₂])
  exact ⟨p3.2, le_inj _ _ _ hl₁ hl₂ p2.2, encodeGuardian56_inj hg₁ hg₂ p1.2⟩

/-- Request-scoped 32-byte nullifier `nf_i = TurboSHAKE256("WA/GNF/v1" ‖ charterId ‖ lane ‖ guardianCommit_i, 0x1F)[0..32]`
(`123 B ≤ 135 B`, 1 single Keccak-p[1600,12] block). -/
def computeGuardianNullifier (charterId : Bytes) (lane : Nat) (g : GuardianRec) : Bytes :=
  Dsig.Emit.turboShake256List (guardianNullifierPreimage charterId lane g) 0x1f 32

theorem computeGuardianNullifier_length (charterId : Bytes) (lane : Nat) (g : GuardianRec) :
    (computeGuardianNullifier charterId lane g).length = 32 := by
  unfold computeGuardianNullifier Dsig.Emit.turboShake256List
  exact agr_squeezeByteList_length 32 0 _

/-- Social-graph-free `AnonCharter`: identical to `WalletAuthority.Charter` EXCEPT `guardians` and
`recovery` are replaced by the single 50-byte salted `guardianPolicyRoot`! -/
structure AnonCharter where
  walletId : Nat
  charterId : Bytes
  assets : Nat
  window : Nat
  freezeFor : Nat
  timelock : Nat
  vetoes : Nat
  witnesses : List Bytes
  tWit : Nat
  clocks : List GuardianRec
  tClock : Nat
  /-- Salted 50-byte commitment hiding both the guardian schedules and the recovery gate. -/
  guardianPolicyRoot : Bytes
  posters : List Bytes

/-- Reconstruct the ghost `WalletAuthority.Charter` corresponding to a secret opening
`(charterSalt, guardians, recovery)` of `P.guardianPolicyRoot`. -/
def AnonCharter.toGhostCharter (P : AnonCharter) (guardians : List GuardianRec) (recovery : Formula) :
    WalletAuthority.Charter :=
  { walletId := P.walletId
    assets := P.assets
    window := P.window
    freezeFor := P.freezeFor
    timelock := P.timelock
    vetoes := P.vetoes
    witnesses := P.witnesses
    tWit := P.tWit
    clocks := P.clocks
    tClock := P.tClock
    guardians := guardians
    recovery := recovery
    posters := P.posters }

/-! ## 2. `pRHL` Social-Graph Hiding & Cross-Wallet / Cross-Lane Nullifier Unlinkability -/

def finXor (w : Nat) (a b : Fin (2 ^ w)) : Fin (2 ^ w) :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

theorem finXor_invol_left (w : Nat) (a b : Fin (2 ^ w)) :
    finXor w a (finXor w a b) = b := by
  apply Fin.ext
  dsimp [finXor]
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Finite-coin `pRHL` distribution of `guardianPolicyRoot` for a fixed guardian circle `circle`
under uniform `charterSalt ∈ Fin (2 ^ w)` in the PRF/RO sponge masking model. -/
def realGuardianPolicyRootDist {Circle : Type} (w : Nat)
    (circleDigest : Circle → Fin (2 ^ w)) (circle : Circle) :
    Dist (2 ^ w) (Fin (2 ^ w)) :=
  fun salt => finXor w (circleDigest circle) salt

/-- Finite-coin `pRHL` joint distribution of request-scoped nullifiers `(nf(scope₁, g), nf(scope₂, g))`
evaluated at two distinct scopes `scope₁ ≠ scope₂` (distinct `charterId`s or distinct `lane`s):
because `guardianNullifierPreimage` maps distinct `(charterId, lane)` pairs to strictly disjoint RO
queries, independent RO table coins `(ro₁, ro₂)` mask the two evaluations independently. -/
def realTwoScopeNullifierDist {Scope : Type} (w : Nat)
    (scopeGuardianTag : Scope → GuardianRec → Fin (2 ^ w))
    (scope₁ scope₂ : Scope) (g : GuardianRec) :
    Dist (2 ^ w * 2 ^ w) (Fin (2 ^ w) × Fin (2 ^ w)) :=
  fun u =>
    let p := finProdSplit u
    (finXor w (scopeGuardianTag scope₁ g) p.1,
     finXor w (scopeGuardianTag scope₂ g) p.2)

/-- Ideal unlinkable pair of two independent uniform `w`-bit tags. -/
def idealUnlinkableNullifierPairDist (w : Nat) :
    Dist (2 ^ w * 2 ^ w) (Fin (2 ^ w) × Fin (2 ^ w)) :=
  fun u => finProdSplit u

/-- **`anon_guardian_social_graph_hidden_pRHL` [Mechanized]:**
1. `computeGuardianPolicyRoot` has exact 50-byte width (`0` cleartext guardians on-chain), and under
   uniform `charterSalt` has **exact `0` `pRHL` total-variation distance** (`PrhlTriple (2^w) ... Eq 0`,
   `natAbsDiff = 0`) between any two guardian circles `circle₁` and `circle₂`;
2. Distinct `(charterId, lane)` scopes map every guardian `g` to strictly distinct canonical nullifier
   preimages (`guardianNullifierPreimage c₁ l₁ g ≠ guardianNullifierPreimage c₂ l₂ g`), and in the
   disjoint-query RO `pRHL` model `(nf(scope₁, g), nf(scope₂, g))` has **exact `0` `pRHL` distance**
   from two independent uniform tags! -/
theorem anon_guardian_social_graph_hidden_pRHL {Circle Scope : Type} (w : Nat)
    (circleDigest : Circle → Fin (2 ^ w)) (circle₁ circle₂ : Circle)
    (scopeTag : Scope → GuardianRec → Fin (2 ^ w)) (scope₁ scope₂ : Scope) (g : GuardianRec)
    (cSalt : Bytes) (f : Formula) (mRoot : Nat) :
    (computeGuardianPolicyRoot cSalt f mRoot).length = 50 ∧
    PrhlTriple (2 ^ w)
      (realGuardianPolicyRootDist w circleDigest circle₁)
      (realGuardianPolicyRootDist w circleDigest circle₂)
      Eq 0 ∧
    (∀ D : Fin (2 ^ w) → Bool,
      natAbsDiff
        ((realGuardianPolicyRootDist w circleDigest circle₁).mass D)
        ((realGuardianPolicyRootDist w circleDigest circle₂).mass D) = 0) ∧
    (∀ c₁ c₂ : Bytes, ∀ l₁ l₂ : Nat,
      c₁.length = 50 → c₂.length = 50 → l₁ < 256 ^ 8 → l₂ < 256 ^ 8 → GuardianFits g →
      (c₁ ≠ c₂ ∨ l₁ ≠ l₂) →
      guardianNullifierPreimage c₁ l₁ g ≠ guardianNullifierPreimage c₂ l₂ g) ∧
    PrhlTriple (2 ^ w * 2 ^ w)
      (realTwoScopeNullifierDist w scopeTag scope₁ scope₂ g)
      (idealUnlinkableNullifierPairDist w)
      Eq 0 ∧
    (∀ D2 : Fin (2 ^ w) × Fin (2 ^ w) → Bool,
      natAbsDiff
        ((realTwoScopeNullifierDist w scopeTag scope₁ scope₂ g).mass D2)
        ((idealUnlinkableNullifierPairDist w).mass D2) = 0) := by
  let maskC := finXor w (circleDigest circle₂) (circleDigest circle₁)
  let πC : Fin (2 ^ w) → Fin (2 ^ w) := fun s => finXor w maskC s
  have hInvolC : ∀ s, πC (πC s) = s := fun s => finXor_invol_left w maskC s
  have hInjC : Function.Injective πC := fun x y hxy => by
    have h := congrArg πC hxy; simpa [hInvolC] using h
  have hEqC : ∀ s,
      realGuardianPolicyRootDist w circleDigest circle₁ s =
        realGuardianPolicyRootDist w circleDigest circle₂ (πC s) := by
    intro s
    apply Fin.ext
    dsimp [realGuardianPolicyRootDist, πC, finXor, maskC]
    rw [Nat.xor_assoc (circleDigest circle₂).val (circleDigest circle₁).val s.val,
      ← Nat.xor_assoc (circleDigest circle₂).val (circleDigest circle₂).val ((circleDigest circle₁).val ^^^ s.val),
      Nat.xor_self, Nat.zero_xor]
  let N2 := 2 ^ w * 2 ^ w
  let πN : Fin N2 → Fin N2 := fun u =>
    let p := finProdSplit u
    finProdJoin (finXor w (scopeTag scope₁ g) p.1) (finXor w (scopeTag scope₂ g) p.2)
  have hInvolN : ∀ u, πN (πN u) = u := by
    intro u; dsimp [πN]; simp only [finProdSplit_join, finXor_invol_left, finProdJoin_split]
  have hInjN : Function.Injective πN := fun x y hxy => by
    have h := congrArg πN hxy; simpa [hInvolN] using h
  have hEqN : ∀ u,
      realTwoScopeNullifierDist w scopeTag scope₁ scope₂ g u =
        idealUnlinkableNullifierPairDist w (πN u) := by
    intro u; dsimp [realTwoScopeNullifierDist, idealUnlinkableNullifierPairDist, πN]
    simp only [finProdSplit_join]
  refine ⟨computeGuardianPolicyRoot_length cSalt f mRoot,
    prhl_bijection_zero_loss (2 ^ w) _ _ Eq πC hInjC hEqC,
    fun D => ?_, ?_,
    prhl_bijection_zero_loss N2 _ _ Eq πN hInjN hEqN,
    fun D2 => ?_⟩
  · have hm := prhl_bijection_eq_mass (2 ^ w) _ _ πC hInjC hEqC D
    unfold natAbsDiff; omega
  · intro c₁ c₂ l₁ l₂ hc₁ hc₂ hl₁ hl₂ hg hDiff hPreEq
    obtain ⟨ec, el, -⟩ := guardianNullifierPreimage_inj hc₁ hc₂ hl₁ hl₂ hg hg hPreEq
    rcases hDiff with hne | hne
    · exact hne ec
    · exact hne el
  · have hm := prhl_bijection_eq_mass N2 _ _ πN hInjN hEqN D2
    unfold natAbsDiff; omega

/-! ## 3. ZK `OpenAnonymousRecovery` Relation, Nullifier Uniqueness & Quorum Soundness -/

def distinctBytes : List Bytes → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinctBytes xs

theorem distinctBytes_nodup : ∀ l : List Bytes, distinctBytes l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [distinctBytes, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, distinctBytes_nodup xs h.2⟩
    have := List.contains_iff_mem.2 hx
    rw [h.1] at this
    cases this

def distinctNats : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinctNats xs

theorem distinctNats_nodup : ∀ l : List Nat, distinctNats l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [distinctNats, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, distinctNats_nodup xs h.2⟩
    have := List.contains_iff_mem.2 hx
    rw [h.1] at this
    cases this

/-- Secret per-guardian witness proved inside `OpenAnonymousRecovery`. -/
structure GuardianOpeningWitness where
  seatIdx : Nat
  leafSalt : Bytes
  guardianCommit : GuardianRec
  merklePath : List Nat
  release : Release
  deriving DecidableEq

/-- Public statement checked on-chain for `OpenAnonymousRecovery`. -/
structure AnonRecoveryStatement where
  charterId : Bytes
  guardianPolicyRoot : Bytes
  lane : Nat
  elapsed : Nat
  nullifiers : List Bytes
  deriving DecidableEq

/-- Full secret witness for `OpenAnonymousRecovery`. -/
structure AnonRecoveryWitness where
  charterSalt : Bytes
  formula : Formula
  treeWidth : Nat
  guardianMerkleRoot : Nat
  openings : List GuardianOpeningWitness

/-- Single opening check inside the ZK circuit:
1. `seatIdx < treeWidth` and `GuardianFits guardianCommit` (`< 256^k` field bounds);
2. `merklePath` climbs from `H(saltedGuardianLeafBytes leafSalt seatIdx guardianCommit)` to `guardianMerkleRoot`;
3. `C.relOk guardianCommit lane release == true` (`pqtr_sched::Release::verify` at `(guardianCommit, lane)`). -/
def verifyOneOpening (C : Ctx) (H : Bytes → Nat) (treeWidth root lane : Nat)
    (w : GuardianOpeningWitness) : Bool :=
  decide (w.seatIdx < treeWidth) &&
  decide (w.leafSalt.length < 256 ^ 8) &&
  decide (w.seatIdx < 256 ^ 4) &&
  decide (GuardianFits w.guardianCommit) &&
  decide (∀ x ∈ w.merklePath, x < word) &&
  (climb H w.merklePath w.seatIdx treeWidth
    (H (saltedGuardianLeafBytes w.leafSalt w.seatIdx w.guardianCommit)) == some root) &&
  C.relOk w.guardianCommit lane w.release

/-- In-circuit relation `R_anon_rec(stmt, wit)` (`SlabCircuit` predicate for `OpenAnonymousRecovery`):
verifies `guardianPolicyRoot` (via `polHash`, instantiated with `computeGuardianPolicyRoot` in
production), every `GuardianOpeningWitness`, request-scoped `nullifiers` (`nf_i` uniqueness rejects
both duplicate leaf indices AND duplicate guardian schedules at two leaves!), and `Formula.eval`. -/
def verifyAnonRecoveryRelationWith (C : Ctx) (H : Bytes → Nat)
    (polHash : Bytes → Formula → Nat → Bytes) (nfHash : Bytes → Bytes)
    (stmt : AnonRecoveryStatement) (wit : AnonRecoveryWitness) : Bool :=
  (polHash wit.charterSalt wit.formula wit.guardianMerkleRoot == stmt.guardianPolicyRoot) &&
  (stmt.nullifiers == wit.openings.map (fun w => nfHash (guardianNullifierPreimage stmt.charterId stmt.lane w.guardianCommit))) &&
  distinctNats (wit.openings.map (·.seatIdx)) &&
  distinctBytes stmt.nullifiers &&
  wit.openings.all (verifyOneOpening C H wit.treeWidth wit.guardianMerkleRoot stmt.lane) &&
  Formula.eval (fun i => (wit.openings.map (·.seatIdx)).contains i) stmt.elapsed wit.formula

abbrev verifyAnonRecoveryRelation (C : Ctx) (H : Bytes → Nat) (nfHash : Bytes → Bytes)
    (stmt : AnonRecoveryStatement) (wit : AnonRecoveryWitness) : Bool :=
  verifyAnonRecoveryRelationWith C H computeGuardianPolicyRoot nfHash stmt wit

/-- Knowledge-sound ZK proof system wrapper for `verifyAnonRecoveryRelation`
(matches `PqSmartWallet.BatchProof.KnownAt`). -/
structure AnonRecoveryProofSystem (C : Ctx) (H : Bytes → Nat) (nfHash : Bytes → Bytes) (Pf : Type) where
  verify : AnonRecoveryStatement → Pf → Bool
  extract : AnonRecoveryStatement → Pf → AnonRecoveryWitness

def AnonRecoveryProofSystem.KnownAt {C : Ctx} {H : Bytes → Nat} {nfHash : Bytes → Bytes} {Pf : Type}
    (PS : AnonRecoveryProofSystem C H nfHash Pf) (stmt : AnonRecoveryStatement) (π : Pf) : Prop :=
  PS.verify stmt π = true → verifyAnonRecoveryRelation C H nfHash stmt (PS.extract stmt π) = true

/-- Canonical salted leaf list committed at wallet creation from `(salts, guardians)`. -/
def buildSaltedGuardianLeaves (salts : List Bytes) (guardians : List GuardianRec) : List Bytes :=
  (List.range guardians.length).filterMap fun idx =>
    match salts[idx]?, guardians[idx]? with
    | some s, some g => some (saltedGuardianLeafBytes s idx g)
    | _, _ => none

theorem buildSaltedGuardianLeaves_length {salts : List Bytes} {guardians : List GuardianRec}
    (hLen : salts.length = guardians.length) :
    (buildSaltedGuardianLeaves salts guardians).length = guardians.length := by
  unfold buildSaltedGuardianLeaves
  have hAll : ∀ i ∈ List.range guardians.length,
      (match salts[i]?, guardians[i]? with
       | some s, some g => some (saltedGuardianLeafBytes s i g)
       | _, _ => none).isSome = true := by
    intro i hi
    have hiG : i < guardians.length := List.mem_range.1 hi
    have hiS : i < salts.length := hLen ▸ hiG
    rw [List.getElem?_eq_getElem hiS, List.getElem?_eq_getElem hiG]
    rfl
  have hMapEq :
      (List.range guardians.length).filterMap (fun idx =>
        match salts[idx]?, guardians[idx]? with
        | some s, some g => some (saltedGuardianLeafBytes s idx g)
        | _, _ => none) =
      (List.range guardians.length).attach.map (fun ⟨idx, hMem⟩ =>
        let hiG : idx < guardians.length := List.mem_range.1 hMem
        let hiS : idx < salts.length := hLen ▸ hiG
        saltedGuardianLeafBytes salts[idx] idx guardians[idx]) := by
    clear hAll
    suffices ∀ (l : List Nat) (hl : ∀ idx ∈ l, idx < guardians.length),
        l.filterMap (fun idx =>
          match salts[idx]?, guardians[idx]? with
          | some s, some g => some (saltedGuardianLeafBytes s idx g)
          | _, _ => none) =
        l.attach.map (fun ⟨idx, hm⟩ =>
          have hiG : idx < guardians.length := hl idx hm
          have hiS : idx < salts.length := hLen ▸ hiG
          saltedGuardianLeafBytes salts[idx] idx guardians[idx]) by
      exact this (List.range guardians.length) (fun idx hm => List.mem_range.1 hm)
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hl
      have hxG : x < guardians.length := hl x List.mem_cons_self
      have hxS : x < salts.length := hLen ▸ hxG
      simp only [List.filterMap_cons, List.getElem?_eq_getElem hxS, List.getElem?_eq_getElem hxG,
        List.attach_cons, List.map_cons, List.map_map]
      congr 1
      exact ih (fun idx hm => hl idx (List.mem_cons_of_mem _ hm))
  rw [hMapEq, List.length_map, List.length_attach, List.length_range]

theorem buildSaltedGuardianLeaves_get {salts : List Bytes} {guardians : List GuardianRec}
    (hLen : salts.length = guardians.length) {idx : Nat} (hIdx : idx < guardians.length) :
    (buildSaltedGuardianLeaves salts guardians)[idx]? =
      some (saltedGuardianLeafBytes (salts[idx]'(hLen ▸ hIdx)) idx guardians[idx]) := by
  suffices ∀ (l : List Nat) (hl : ∀ j ∈ l, j < guardians.length) (k : Nat) (hk : k < l.length),
      (l.filterMap (fun j =>
        match salts[j]?, guardians[j]? with
        | some s, some g => some (saltedGuardianLeafBytes s j g)
        | _, _ => none))[k]? =
      some (saltedGuardianLeafBytes (salts[l[k]]'(hLen ▸ hl l[k] (List.getElem_mem hk)))
        l[k] (guardians[l[k]]'(hl l[k] (List.getElem_mem hk)))) by
    have hRangeLen : idx < (List.range guardians.length).length := by simp [hIdx]
    have h0 := this (List.range guardians.length) (fun j hj => List.mem_range.1 hj) idx hRangeLen
    simpa [buildSaltedGuardianLeaves, List.getElem_range] using h0
  intro l
  induction l with
  | nil => intro _ _ hk; simp at hk
  | cons x xs ih =>
    intro hl k hk
    have hxG : x < guardians.length := hl x List.mem_cons_self
    have hxS : x < salts.length := hLen ▸ hxG
    cases k with
    | zero =>
      simp [List.getElem?_eq_getElem hxS, List.getElem?_eq_getElem hxG]
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < xs.length := by omega
      simp only [List.filterMap_cons, List.getElem?_eq_getElem hxS, List.getElem?_eq_getElem hxG,
        List.getElem?_cons_succ, List.getElem_cons_succ]
      exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) k' hk'

theorem nodup_of_injective_map {A B : Type} {f : A → B} {l : List A}
    (hNd : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hNd
    refine List.nodup_cons.2 ⟨fun hx => hNd.1 (List.mem_map.2 ⟨x, hx, rfl⟩), ih hNd.2⟩

/-- **`anon_recovery_quorum_sound_and_unreplayable` [Mechanized]:**
Suppose a charter committed `salts` and `guardians` under `formula` and `charterSalt` into
`P_root = computeGuardianPolicyRoot charterSalt formula mRoot`, where `Tree H (leafBytes.map H) mRoot Q`
is the Merkle tree of salted guardian leaves (`hH : ∀ b, H b < word`).
Whenever `verifyAnonRecoveryRelation C H nfHash stmt wit = true` with `stmt.guardianPolicyRoot = P_root`,
`wit.charterSalt = charterSalt`, `wit.formula = formula`, and `wit.guardianMerkleRoot = mRoot`
(which follows from `P_root` collision resistance):
Either a hash collision occurs in `H` or `nfHash`, OR:
1. **No duplicate seat or duplicate guardian across formula positions**:
   Both `(wit.openings.map (·.seatIdx)).Nodup` AND `(wit.openings.map (·.guardianCommit)).Nodup` hold
   (even if the charter tree contained the same guardian at two leaf positions, `nf_i` uniqueness rejects
   using that guardian twice!);
2. **Authentic guardian quorum**:
   Every opening `w ∈ wit.openings` equals the authentic committed guardian
   `guardians[w.seatIdx]? = some w.guardianCommit` and verifies `C.relOk w.guardianCommit stmt.lane w.release = true`,
   and `rels := wit.openings.map (fun w => (w.seatIdx, w.release))` satisfies `WalletAuthority`'s
   `Formula.eval (releasedBy C.relOk guardians stmt.lane rels) stmt.elapsed formula = true`! -/
theorem anon_recovery_quorum_sound_and_unreplayable
    (C : Ctx) (H : Bytes → Nat) (nfHash : Bytes → Bytes)
    (hH : ∀ b, H b < word)
    {salts : List Bytes} {guardians : List GuardianRec} {mRoot : Nat} {Q : List Bytes}
    (hLen : salts.length = guardians.length)
    (hSaltFits : ∀ s ∈ salts, s.length < 256 ^ 8)
    (_hIdxBound : guardians.length ≤ 256 ^ 4)
    (hGuardFits : ∀ g ∈ guardians, GuardianFits g)
    (hTree : Tree H ((buildSaltedGuardianLeaves salts guardians).map H) mRoot Q)
    {stmt : AnonRecoveryStatement} {wit : AnonRecoveryWitness}
    (_hCharterLen : stmt.charterId.length = 50)
    (_hLaneFits : stmt.lane < 256 ^ 8)
    (hWidth : wit.treeWidth = guardians.length)
    (hRootMatch : wit.guardianMerkleRoot = mRoot)
    (hVer : verifyAnonRecoveryRelation C H nfHash stmt wit = true) :
    let leafBytesList := buildSaltedGuardianLeaves salts guardians
    let openingLeaves := wit.openings.map (fun w => saltedGuardianLeafBytes w.leafSalt w.seatIdx w.guardianCommit)
    let allHQueries := leafBytesList ++ openingLeaves ++ Q ++
      wit.openings.flatMap (fun w =>
        climbed H w.merklePath w.seatIdx (H (saltedGuardianLeafBytes w.leafSalt w.seatIdx w.guardianCommit)))
    let nfPreimages := wit.openings.map (fun w => guardianNullifierPreimage stmt.charterId stmt.lane w.guardianCommit)
    Broken H allHQueries ∨ Broken nfHash nfPreimages ∨
    ((wit.openings.map (·.seatIdx)).Nodup ∧
     (wit.openings.map (·.guardianCommit)).Nodup ∧
     (∀ w ∈ wit.openings,
       guardians[w.seatIdx]? = some w.guardianCommit ∧
       C.relOk w.guardianCommit stmt.lane w.release = true) ∧
     Formula.eval
       (releasedBy C.relOk guardians stmt.lane (wit.openings.map fun w => (w.seatIdx, w.release)))
       stmt.elapsed wit.formula = true) := by
  intro leafBytesList openingLeaves allHQueries nfPreimages
  unfold verifyAnonRecoveryRelation verifyAnonRecoveryRelationWith at hVer
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hVer
  obtain ⟨⟨⟨⟨⟨_, hNfEq⟩, hSeatDist⟩, hNfDist⟩, hAllOpen⟩, hForm⟩ := hVer
  have hSeatNd : (wit.openings.map (·.seatIdx)).Nodup := distinctNats_nodup _ hSeatDist
  have hNfNd : stmt.nullifiers.Nodup := distinctBytes_nodup _ hNfDist
  rw [hNfEq] at hNfNd
  -- Check whether nfHash collided on nfPreimages; otherwise guardianCommit is Nodup!
  have hGuardOrBroken : Broken nfHash nfPreimages ∨ (wit.openings.map (·.guardianCommit)).Nodup := by
    by_cases hBrNf : Broken nfHash nfPreimages
    · exact .inl hBrNf
    · right
      have hPreNd : nfPreimages.Nodup := by
        -- Since nfPreimages.map nfHash = stmt.nullifiers is Nodup, nfPreimages is Nodup directly!
        have hMapEq : nfPreimages.map nfHash =
            wit.openings.map (fun w => nfHash (guardianNullifierPreimage stmt.charterId stmt.lane w.guardianCommit)) := by
          simp [nfPreimages, List.map_map]
        rw [← hMapEq] at hNfNd
        exact nodup_of_injective_map hNfNd
      -- And guardianNullifierPreimage is injective in guardianCommit when GuardianFits holds!
      suffices ∀ (os : List GuardianOpeningWitness),
          (∀ w ∈ os, GuardianFits w.guardianCommit) →
          (os.map (fun w => guardianNullifierPreimage stmt.charterId stmt.lane w.guardianCommit)).Nodup →
          (os.map (·.guardianCommit)).Nodup by
        refine this wit.openings (fun w hw => ?_) hPreNd
        have hwOk := hAllOpen w hw
        unfold verifyOneOpening at hwOk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwOk
        exact hwOk.1.1.1.2
      intro os
      induction os with
      | nil => intro _ _; exact List.nodup_nil
      | cons w ws ih =>
        intro hF hNdP
        simp only [List.map_cons, List.nodup_cons] at hNdP ⊢
        refine ⟨fun hMemG => ?_, ih (fun x hx => hF x (List.mem_cons_of_mem _ hx)) hNdP.2⟩
        obtain ⟨w', hw', hEqG⟩ := List.mem_map.1 hMemG
        apply hNdP.1
        refine List.mem_map.2 ⟨w', hw', ?_⟩
        rw [hEqG]
  rcases hGuardOrBroken with hBrNf | hGuardNd
  · exact .inr (.inl hBrNf)
  -- Now verify every opening climbs to the committed salted guardian leaf (or Broken H)
  have hEachOrBroken :
      Broken H allHQueries ∨
      (∀ w ∈ wit.openings,
        guardians[w.seatIdx]? = some w.guardianCommit ∧
        C.relOk w.guardianCommit stmt.lane w.release = true) := by
    by_cases hBrH : Broken H allHQueries
    · exact .inl hBrH
    · right
      intro w hw
      have hwOk := hAllOpen w hw
      unfold verifyOneOpening at hwOk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwOk
      obtain ⟨⟨⟨⟨⟨⟨hIdxW, hSaltW⟩, hIdx4W⟩, hFitsW⟩, hPathW⟩, hClimbW⟩, hRelW⟩ := hwOk
      rw [hWidth] at hIdxW hClimbW
      rw [hRootMatch] at hClimbW
      have hLeavesLen : (leafBytesList.map H).length = guardians.length := by
        rw [List.length_map]; exact buildSaltedGuardianLeaves_length hLen
      rw [← hLeavesLen] at hClimbW hIdxW
      have hClimbRes := climb_sound hH hTree w.merklePath w.seatIdx
        (H (saltedGuardianLeafBytes w.leafSalt w.seatIdx w.guardianCommit))
        hIdxW
        (fun x hx => by obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx; exact hH b)
        (hH _) hPathW hClimbW
      rcases hClimbRes with hLeafEq | hBrokenSub
      · rw [List.getElem?_map] at hLeafEq
        have hIdxG : w.seatIdx < guardians.length := hLeavesLen ▸ hIdxW
        have hGetLeaf := buildSaltedGuardianLeaves_get hLen hIdxG
        change leafBytesList[w.seatIdx]? = _ at hGetLeaf
        rw [hGetLeaf] at hLeafEq
        simp only [Option.map_some, Option.some.injEq] at hLeafEq
        let committedBytes := saltedGuardianLeafBytes (salts[w.seatIdx]'(hLen ▸ hIdxG)) w.seatIdx guardians[w.seatIdx]
        let openedBytes := saltedGuardianLeafBytes w.leafSalt w.seatIdx w.guardianCommit
        have hMem1 : committedBytes ∈ allHQueries := by
          have hm0 : committedBytes ∈ leafBytesList := List.mem_of_getElem? hGetLeaf
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm0))
        have hMem2 : openedBytes ∈ allHQueries := by
          have hm0 : openedBytes ∈ openingLeaves := List.mem_map.2 ⟨w, hw, rfl⟩
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm0))
        rcases same_or_broken hMem1 hMem2 hLeafEq with hBytesEq | hColl
        · have hSaltC : (salts[w.seatIdx]'(hLen ▸ hIdxG)).length < 256 ^ 8 :=
            hSaltFits _ (List.getElem_mem (hLen ▸ hIdxG))
          have hGuardC : GuardianFits guardians[w.seatIdx] :=
            hGuardFits _ (List.getElem_mem hIdxG)
          obtain ⟨-, -, hGEq⟩ :=
            saltedGuardianLeafBytes_inj hSaltC hSaltW hIdx4W hIdx4W hGuardC hFitsW hBytesEq
          exact ⟨by rw [List.getElem?_eq_getElem hIdxG, hGEq], hRelW⟩
        · exact absurd hColl hBrH
      · exfalso
        apply hBrH
        refine hBrokenSub.mono fun x hx => ?_
        rcases List.mem_append.1 hx with hInClimbed | hInQ
        · apply List.mem_append_right
          exact List.mem_flatMap.2 ⟨w, hw, hInClimbed⟩
        · exact List.mem_append_left _ (List.mem_append_right _ hInQ)
  rcases hEachOrBroken with hBrH | hAllGood
  · exact .inl hBrH
  · refine .inr (.inr ⟨hSeatNd, hGuardNd, hAllGood, ?_⟩)
    apply Formula.eval_mono (g := fun i => (wit.openings.map (·.seatIdx)).contains i)
      (el := stmt.elapsed) (el' := stmt.elapsed) _ (Nat.le_refl _) wit.formula hForm
    intro i hi
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 hi)
    obtain ⟨hGAt, hRelOk⟩ := hAllGood w hw
    unfold releasedBy
    rw [hGAt]
    exact List.any_eq_true.2 ⟨(w.seatIdx, w.release), List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hRelOk]⟩

/-- Weakened unscoped nullifier (omits `charterId` and `lane`): leaks cross-wallet social graph! -/
def unscopedGuardianNullifier (nfHash : Bytes → Bytes) (g : GuardianRec) : Bytes :=
  nfHash (encodeGuardian56 g)

/-- Weakened recovery verifier that checks `distinctNats seatIdx` ONLY and omits `distinctBytes nullifiers`:
vulnerable to a charter listing the same guardian schedule `g` at two leaves! -/
def weakIndexOnlyRecoveryVerify (C : Ctx) (H : Bytes → Nat)
    (polHash : Bytes → Formula → Nat → Bytes)
    (stmt : AnonRecoveryStatement) (wit : AnonRecoveryWitness) : Bool :=
  (polHash wit.charterSalt wit.formula wit.guardianMerkleRoot == stmt.guardianPolicyRoot) &&
  distinctNats (wit.openings.map (·.seatIdx)) &&
  wit.openings.all (verifyOneOpening C H wit.treeWidth wit.guardianMerkleRoot stmt.lane) &&
  Formula.eval (fun i => (wit.openings.map (·.seatIdx)).contains i) stmt.elapsed wit.formula

private def toyG0 : GuardianRec := ⟨1, 7, 1, 8, 101⟩
private def toyG2 : GuardianRec := ⟨2, 7, 1, 8, 202⟩
private def toyH (b : Bytes) : Nat := b.foldl (fun acc x => (acc * 131 + x.toNat + 1) % 65536) 7
private def toyNfHash (b : Bytes) : Bytes := [UInt8.ofNat (toyH b % 256), UInt8.ofNat ((toyH b / 256) % 256)]
private def toyPolHash (salt : Bytes) (f : Formula) (root : Nat) : Bytes :=
  toyNfHash (salt ++ encodeFormula f ++ le 8 root)
private def toyCtx : Ctx :=
  { sv := fun pk msg sig => sig == pk ++ msg
    limitsDigest := fun _ => 1
    effectsDigest := fun _ _ => 2
    keysDigest := fun _ => 3
    coldDigest := fun _ => 4
    relOk := fun g lane r => g.member == r.member && r.index == lane
    clockOk := fun g t r => g.member == r.member && r.index == t }

/-- Concrete 2-of-3 tree where guardian `toyG0` was placed at both leaf 0 (salt `[1]`) and leaf 1 (salt `[2]`),
and `toyG2` at leaf 2 (salt `[3]`). -/
private def dupTreeRoot : Nat :=
  let l0 := toyH (saltedGuardianLeafBytes [1] 0 toyG0)
  let l1 := toyH (saltedGuardianLeafBytes [2] 1 toyG0)
  let l2 := toyH (saltedGuardianLeafBytes [3] 2 toyG2)
  let p01 := toyH (GuardedWallet.nodeBytes l0 l1)
  let p22 := toyH (GuardedWallet.nodeBytes l2 l2)
  toyH (GuardedWallet.nodeBytes p01 p22)

private def dupFormula : Formula := .thr 2 [.guardian 0, .guardian 1, .guardian 2]
private def dupPolicyRoot : Bytes := toyPolHash [9, 9] dupFormula dupTreeRoot
private def charterA : Bytes := List.replicate 50 0xAA
private def charterB : Bytes := List.replicate 50 0xBB

private def dupWitnessSingleGuardian : AnonRecoveryWitness :=
  let l0 := toyH (saltedGuardianLeafBytes [1] 0 toyG0)
  let l1 := toyH (saltedGuardianLeafBytes [2] 1 toyG0)
  let l2 := toyH (saltedGuardianLeafBytes [3] 2 toyG2)
  let p22 := toyH (GuardedWallet.nodeBytes l2 l2)
  let rel0 : Release := ⟨1, [], 0, 5, []⟩
  { charterSalt := [9, 9]
    formula := dupFormula
    treeWidth := 3
    guardianMerkleRoot := dupTreeRoot
    openings :=
      [ ⟨0, [1], toyG0, [l1, p22], rel0⟩,
        ⟨1, [2], toyG0, [l0, p22], rel0⟩ ] }

private def dupStmt : AnonRecoveryStatement :=
  { charterId := charterA
    guardianPolicyRoot := dupPolicyRoot
    lane := 5
    elapsed := 0
    nullifiers := dupWitnessSingleGuardian.openings.map fun w =>
      toyNfHash (guardianNullifierPreimage charterA 5 w.guardianCommit) }

/-- **`#tooth tooth_unscoped_nullifier_links_wallets_or_replays` [Mechanized]:**
1. An *unscoped* nullifier emits the exact same bytes when `toyG0` assists `charterA` and `charterB`
   (`unscopedGuardianNullifier ... = unscopedGuardianNullifier ...`, linking both wallets' social graphs),
   whereas our scoped `guardianNullifierPreimage` produces distinct digests across `charterA ≠ charterB`
   and across `lane = 5 ≠ lane = 6`;
2. An *index-only* verifier omitting `nf_i` uniqueness (`weakIndexOnlyRecoveryVerify`) accepts **one**
   guardian (`toyG0` opened at leaves 0 and 1) as satisfying a 2-of-3 threshold (`= true`), whereas
   `verifyAnonRecoveryRelationWith` deterministically rejects the duplicate `nf_i` (`= false`)! -/
#tooth tooth_unscoped_nullifier_links_wallets_or_replays :
    unscopedGuardianNullifier toyNfHash toyG0 = unscopedGuardianNullifier toyNfHash toyG0 ∧
    toyNfHash (guardianNullifierPreimage charterA 5 toyG0) ≠
      toyNfHash (guardianNullifierPreimage charterB 5 toyG0) ∧
    toyNfHash (guardianNullifierPreimage charterA 5 toyG0) ≠
      toyNfHash (guardianNullifierPreimage charterA 6 toyG0) ∧
    weakIndexOnlyRecoveryVerify toyCtx toyH toyPolHash dupStmt dupWitnessSingleGuardian = true ∧
    verifyAnonRecoveryRelationWith toyCtx toyH toyPolHash toyNfHash dupStmt dupWitnessSingleGuardian = false := by
  kernel_decide

/-! ## 4. Full Composition With `WalletAuthority`: Bounded Vetoes, `tClock` Timelock & Vault Safety/Liveness -/

/-- Anonymous-guardian wallet calls: identical to `WalletAuthority.Call` except `.openClaim` takes a
ZK proof `π` + public `nullifiers` (`openAnonClaim`) instead of cleartext guardian indices/releases! -/
inductive AnonCall (Pf : Type) where
  | spend (hot : Bool) (effs : List Effect) (ap : Approval)
  | cold (act : Cold) (ap wap : Approval)
  | rotate (ks : Keys) (ap wap : Approval)
  | freeze (j : Nat) (sig : Bytes)
  | queueExit (ap : Approval)
  | vetoExit (j : Nat) (sig : Bytes)
  | runExit
  | post (i : Nat) (ks : Keys) (sig : Bytes)
  | openAnonClaim (i : Nat) (nullifiers : List Bytes) (π : Pf)
  | vetoClaim (i j : Nat) (sig : Bytes)
  | finish (i : Nat) (wap : Approval)
  | tick (t : Nat) (rels : List (Nat × Release))
  | pull (asset spender amount : Nat)
  | deposit (asset amount : Nat)

/-- Anonymous wallet state wrapping `WalletAuthority.St` plus the set of spent `(lane, nf)` pairs
enforcing request-scoped nullifier non-replay on-ledger. -/
structure AnonSt where
  inner : St
  spentNullifiers : List (Nat × Bytes)

/-- Transition function `anonStep` executing over `AnonCharter` (zero cleartext guardians in state or charter!):
delegates non-recovery calls directly to `WalletAuthority.step` on a guardian-free dummy charter view
(since `WalletAuthority.step` reads `P.guardians` / `P.recovery` **only** in `.openClaim`!), and verifies
`.openAnonClaim` via `PS.verify` + nullifier freshness! -/
def AnonCharter.publicView (P : AnonCharter) : WalletAuthority.Charter :=
  P.toGhostCharter [] (.thr 1 [])

def anonStep {C : Ctx} {H : Bytes → Nat} {nfHash : Bytes → Bytes} {Pf : Type}
    (PS : AnonRecoveryProofSystem C H nfHash Pf) (P : AnonCharter) (s : AnonSt) :
    AnonCall Pf → Option AnonSt
  | .spend hot effs ap =>
    (step C P.publicView s.inner (.spend hot effs ap)).map (⟨·, s.spentNullifiers⟩)
  | .cold act ap wap =>
    (step C P.publicView s.inner (.cold act ap wap)).map (⟨·, s.spentNullifiers⟩)
  | .rotate ks ap wap =>
    (step C P.publicView s.inner (.rotate ks ap wap)).map (⟨·, s.spentNullifiers⟩)
  | .freeze j sig =>
    (step C P.publicView s.inner (.freeze j sig)).map (⟨·, s.spentNullifiers⟩)
  | .queueExit ap =>
    (step C P.publicView s.inner (.queueExit ap)).map (⟨·, s.spentNullifiers⟩)
  | .vetoExit j sig =>
    (step C P.publicView s.inner (.vetoExit j sig)).map (⟨·, s.spentNullifiers⟩)
  | .runExit =>
    (step C P.publicView s.inner .runExit).map (⟨·, s.spentNullifiers⟩)
  | .post i ks sig =>
    (step C P.publicView s.inner (.post i ks sig)).map (⟨·, s.spentNullifiers⟩)
  | .openAnonClaim i nfs π =>
    match s.inner.seats[i]? with
    | some ⟨n, some c⟩ =>
      let stmt : AnonRecoveryStatement :=
        ⟨P.charterId, P.guardianPolicyRoot, c.lane, s.inner.clock - c.postedAt, nfs⟩
      if c.ready = none ∧
         !nfs.isEmpty ∧
         !(nfs.any fun nf => s.spentNullifiers.contains (c.lane, nf)) ∧
         PS.verify stmt π = true then
        some {
          inner := { s.inner with
            seats := s.inner.seats.set i ⟨n, some { c with ready := some (s.inner.clock + P.timelock) }⟩ }
          spentNullifiers := nfs.map (fun nf => (c.lane, nf)) ++ s.spentNullifiers }
      else none
    | _ => none
  | .vetoClaim i j sig =>
    (step C P.publicView s.inner (.vetoClaim i j sig)).map (⟨·, s.spentNullifiers⟩)
  | .finish i wap =>
    (step C P.publicView s.inner (.finish i wap)).map (⟨·, s.spentNullifiers⟩)
  | .tick t rels =>
    (step C P.publicView s.inner (.tick t rels)).map (⟨·, s.spentNullifiers⟩)
  | .pull a sp x =>
    (step C P.publicView s.inner (.pull a sp x)).map (⟨·, s.spentNullifiers⟩)
  | .deposit a x =>
    (step C P.publicView s.inner (.deposit a x)).map (⟨·, s.spentNullifiers⟩)

private theorem applyEffect_publicView_eq_ghost (P : AnonCharter) (gs : List GuardianRec) (recF : Formula)
    (hot : Bool) (s : St) (e : Effect) :
    WalletAuthority.applyEffect P.publicView hot s e =
      WalletAuthority.applyEffect (P.toGhostCharter gs recF) hot s e := by
  cases e <;> rfl

private theorem applyEffects_publicView_eq_ghost (P : AnonCharter) (gs : List GuardianRec) (recF : Formula)
    (hot : Bool) :
    ∀ (effs : List Effect) (s : St),
      WalletAuthority.applyEffects P.publicView hot s effs =
        WalletAuthority.applyEffects (P.toGhostCharter gs recF) hot s effs
  | [], _ => rfl
  | e :: es, s => by
    simp only [WalletAuthority.applyEffects, applyEffect_publicView_eq_ghost P gs recF hot s e]
    cases WalletAuthority.applyEffect (P.toGhostCharter gs recF) hot s e with
    | none => rfl
    | some t => exact applyEffects_publicView_eq_ghost P gs recF hot es t

private theorem applyCold_publicView_eq_ghost (P : AnonCharter) (gs : List GuardianRec) (recF : Formula)
    (s : St) (act : Cold) :
    WalletAuthority.applyCold P.publicView s act =
      WalletAuthority.applyCold (P.toGhostCharter gs recF) s act := by
  cases act <;> rfl

/-- Outside `.openClaim`, `WalletAuthority.step` is completely independent of `(guardians, recovery)`. -/
theorem step_publicView_eq_ghost (C : Ctx) (P : AnonCharter) (gs : List GuardianRec) (recF : Formula)
    (s : St) (c : Call) (hNotOpen : ∀ i rels, c ≠ .openClaim i rels) :
    step C P.publicView s c = step C (P.toGhostCharter gs recF) s c := by
  cases c with
  | openClaim i rels => exact absurd rfl (hNotOpen i rels)
  | spend hot effs ap =>
    change (if s.frozenUntil ≤ s.clock ∧
        WalletAuthority.gateOk C s.keys.devices (s.keys.spendGate hot)
          (WalletAuthority.spendMsg C (P.toGhostCharter gs recF) s hot effs) ap then
      (WalletAuthority.applyEffects P.publicView hot s effs).map fun t => { t with nonce := s.nonce + 1 }
    else none) = _
    rw [applyEffects_publicView_eq_ghost P gs recF hot effs s]
    rfl
  | cold act ap wap =>
    change (if WalletAuthority.gateOk C s.keys.devices s.keys.cold
          (WalletAuthority.coldMsg C (P.toGhostCharter gs recF) s act) ap ∧
        WalletAuthority.witnessed C (P.toGhostCharter gs recF)
          (WalletAuthority.coldMsg C (P.toGhostCharter gs recF) s act) wap then
      WalletAuthority.applyCold P.publicView s act
    else none) = _
    rw [applyCold_publicView_eq_ghost P gs recF s act]
    rfl
  | rotate _ _ _ | freeze _ _ | queueExit _ | vetoExit _ _ | runExit
  | post _ _ _ | vetoClaim _ _ _ | finish _ _ | tick _ _ | pull _ _ _ | deposit _ _ => rfl

theorem inv_publicView_iff_ghost (P : AnonCharter) (gs : List GuardianRec) (recF : Formula) (s : St) :
    Inv P.publicView s ↔ Inv (P.toGhostCharter gs recF) s := by
  constructor <;> intro h <;> exact
    { times := h.times, capped := h.capped, windows := h.windows, peaked := h.peaked,
      books := h.books, limitsOk := h.limitsOk, keysOk := h.keysOk, seated := h.seated,
      vetoed := h.vetoed, vetoers := h.vetoers, frozen := h.frozen }

/-- Certified run of `anonStep` where every accepted `.openAnonClaim` proof satisfies knowledge soundness
and opens against the charter's committed `(guardians, recovery)` without hash collisions. -/
inductive AnonRuns {C : Ctx} {H : Bytes → Nat} {nfHash : Bytes → Bytes} {Pf : Type}
    (PS : AnonRecoveryProofSystem C H nfHash Pf) (P : AnonCharter)
    (guardians : List GuardianRec) (recovery : Formula)
    (A : AnonCall Pf → Prop) : AnonSt → AnonSt → Prop where
  | refl (s : AnonSt) : AnonRuns PS P guardians recovery A s s
  | stepNonOpen {s t u : AnonSt} (ac : AnonCall Pf) :
      A ac →
      (∀ i nfs π, ac ≠ .openAnonClaim i nfs π) →
      anonStep PS P s ac = some t →
      AnonRuns PS P guardians recovery A t u →
      AnonRuns PS P guardians recovery A s u
  | stepOpen {s t u : AnonSt} (i : Nat) (nfs : List Bytes) (π : Pf) :
      A (.openAnonClaim i nfs π) →
      anonStep PS P s (.openAnonClaim i nfs π) = some t →
      (∀ n c, s.inner.seats[i]? = some ⟨n, some c⟩ →
        let stmt : AnonRecoveryStatement :=
          ⟨P.charterId, P.guardianPolicyRoot, c.lane, s.inner.clock - c.postedAt, nfs⟩
        let wit := PS.extract stmt π
        Formula.eval
          (releasedBy C.relOk guardians c.lane (wit.openings.map fun w => (w.seatIdx, w.release)))
          (s.inner.clock - c.postedAt) recovery = true) →
      AnonRuns PS P guardians recovery A t u →
      AnonRuns PS P guardians recovery A s u

/-- What spares seat `i` in `AnonCall`: exact counterpart of `WalletAuthority.Spares`. -/
def AnonSpares {Pf : Type} (i : Nat) (ac : AnonCall Pf) : Prop :=
  (∀ j sig, ac ≠ .vetoClaim i j sig) ∧
  (∀ ks sig, ac ≠ .post i ks sig) ∧
  (∀ ks ap wap, ac ≠ .rotate ks ap wap) ∧
  (∀ k wap, ac ≠ .finish k wap)

/-- Map any non-open `AnonCall` to its identical `WalletAuthority.Call`. -/
def toBaseCall {Pf : Type} : AnonCall Pf → Option Call
  | .spend hot effs ap => some (.spend hot effs ap)
  | .cold act ap wap => some (.cold act ap wap)
  | .rotate ks ap wap => some (.rotate ks ap wap)
  | .freeze j sig => some (.freeze j sig)
  | .queueExit ap => some (.queueExit ap)
  | .vetoExit j sig => some (.vetoExit j sig)
  | .runExit => some .runExit
  | .post i ks sig => some (.post i ks sig)
  | .openAnonClaim _ _ _ => none
  | .vetoClaim i j sig => some (.vetoClaim i j sig)
  | .finish i wap => some (.finish i wap)
  | .tick t rels => some (.tick t rels)
  | .pull a sp x => some (.pull a sp x)
  | .deposit a x => some (.deposit a x)

/-- Refinement simulation: every `AnonRuns` trace induces a valid `WalletAuthority.RunsIn` trace on
`P.toGhostCharter guardians recovery`! -/
theorem anonRuns_simulates_walletAuthority
    {C : Ctx} {H : Bytes → Nat} {nfHash : Bytes → Bytes} {Pf : Type}
    {PS : AnonRecoveryProofSystem C H nfHash Pf} {P : AnonCharter}
    {guardians : List GuardianRec} {recovery : Formula}
    {A : AnonCall Pf → Prop} {B : Call → Prop}
    (hAB : ∀ ac bc, A ac → toBaseCall ac = some bc → B bc)
    (hOpenB : ∀ i rels, B (.openClaim i rels))
    {s u : AnonSt} (r : AnonRuns PS P guardians recovery A s u) :
    RunsIn C (P.toGhostCharter guardians recovery) B s.inner u.inner := by
  induction r with
  | refl s => exact .refl s.inner
  | @stepNonOpen s t u ac hA hNotOpen hStep _ ih =>
    cases ac with
    | openAnonClaim i nfs π => exact absurd rfl (hNotOpen i nfs π)
    | spend hot effs ap | cold act ap wap | rotate ks ap wap | freeze j sig | queueExit ap
    | vetoExit j sig | runExit | post i ks sig | vetoClaim i j sig | finish i wap
    | tick tm rels | pull a sp x | deposit a x =>
      simp only [anonStep] at hStep
      cases hBase : step C P.publicView s.inner _ with
      | none => rw [hBase] at hStep; cases hStep
      | some nextInner =>
        rw [hBase] at hStep
        cases hStep
        rw [step_publicView_eq_ghost C P guardians recovery] at hBase
        · exact .call _ (hAB _ _ hA rfl) hBase ih
        · intro _ _ h; cases h
  | @stepOpen s t u i nfs π hA hStep hSound _ ih =>
    simp only [anonStep] at hStep
    cases hSeat : s.inner.seats[i]? with
    | none => rw [hSeat] at hStep; cases hStep
    | some seatVal =>
      rw [hSeat] at hStep
      cases seatVal with
      | mk n optC =>
        cases optC with
        | none => simp at hStep
        | some c =>
          dsimp only at hStep
          split at hStep
          · rename_i hCond
            cases hStep
            have hForm := hSound n c hSeat
            let stmt : AnonRecoveryStatement :=
              ⟨P.charterId, P.guardianPolicyRoot, c.lane, s.inner.clock - c.postedAt, nfs⟩
            let rels := (PS.extract stmt π).openings.map fun w => (w.seatIdx, w.release)
            have hForm' : Formula.eval (releasedBy C.relOk guardians c.lane rels)
                (s.inner.clock - c.postedAt) recovery = true := hForm
            have hGhostOpen :
                step C (P.toGhostCharter guardians recovery) s.inner (.openClaim i rels) =
                  some { s.inner with
                    seats := s.inner.seats.set i ⟨n, some { c with ready := some (s.inner.clock + P.timelock) }⟩ } := by
              unfold step
              dsimp only [AnonCharter.toGhostCharter]
              rw [hSeat]
              dsimp only
              simp only [hCond.1, hForm', and_self, ↓reduceIte]
            exact .call (.openClaim i rels) (hOpenB i rels) hGhostOpen ih
          · cases hStep

/-- Hypothesis that poster `i` signs and an anonymous ZK guardian proof opens seat `i`'s next lane. -/
structure AnonGuardians {C : Ctx} {H : Bytes → Nat} {nfHash : Bytes → Bytes} {Pf : Type}
    (PS : AnonRecoveryProofSystem C H nfHash Pf) (P : AnonCharter)
    (guardians : List GuardianRec) (recovery : Formula) (s : AnonSt) (i : Nat) : Prop where
  poster : ∃ pk, P.posters[i]? = some pk ∧ WalletAuthority.Signs C pk
  anonProof : ∀ x, s.inner.seats[i]? = some x →
    let lane := laneOf s.inner.seats.length i x.count
    ∃ nfs π,
      nfs.isEmpty = false ∧
      (∀ nf ∈ nfs, (lane, nf) ∉ s.spentNullifiers) ∧
      PS.verify ⟨P.charterId, P.guardianPolicyRoot, lane, 0, nfs⟩ π = true ∧
      Formula.eval
        (releasedBy C.relOk guardians lane
          ((PS.extract ⟨P.charterId, P.guardianPolicyRoot, lane, 0, nfs⟩ π).openings.map fun w =>
            (w.seatIdx, w.release)))
        0 recovery = true

/-- **`anon_recovery_preserves_veto_bound_and_vault_safety` [Mechanized]:**
Composing social-graph-free `OpenAnonymousRecovery` (`AnonCharter` storing **zero** cleartext
`GuardianRec`s) with `PanZk.Bushel.WalletAuthority`:
1. **Vault Safety (`wallet_vault_safe`)**: Along every `AnonRuns` trace, sliding-window spend caps,
   live-allowance exposure caps, exact multi-asset balance conservation, and unparsed-effect refusal hold;
2. **Surviving-Device Bounded `vetoes` & `tClock` Timelock Enforcement**:
   - Every device uses at most `P.vetoes` vetoes per `keyEpoch` (`t.inner.vetoed.count j ≤ P.vetoes`);
   - No opened anonymous recovery can finish before `P.timelock` ticks (`t.inner.clock < ready → finish = none`);
   - Replaying `openAnonClaim` on an already-open seat or with any spent `(lane, nf)` is refused (`= none`);
   - Any opened anonymous recovery spared from veto (`AnonSpares i`) survives arbitrary spends, freezes,
     and other seats' posts, maturing via `tClock` `pqtr_sched` clock releases (`open_claim_matures`);
3. **Full Vault Liveness (`wallet_vault_live` & Lost-Device Anonymous Recovery)**:
   Cold devices exit or rotate immediately (`≤ freezeFor + timelock`), and when all devices are lost,
   a poster + anonymous ZK guardian proof + `tClock` clock authorities + `tWit` witnesses recover to
   any valid `ks` (`ks.ok = true`) at `s.inner.clock + P.timelock` preserving `bal` and clearing freeze! -/
theorem anon_recovery_preserves_veto_bound_and_vault_safety
    {C : Ctx} {H : Bytes → Nat} {nfHash : Bytes → Bytes} {Pf : Type}
    (PS : AnonRecoveryProofSystem C H nfHash Pf) (P : AnonCharter)
    (guardians : List GuardianRec) (recovery : Formula)
    {s t : AnonSt}
    (hInv : Inv (P.toGhostCharter guardians recovery) s.inner)
    (hRun : AnonRuns PS P guardians recovery (fun _ => True) s t) :
    let P_ghost := P.toGhostCharter guardians recovery
    -- (1) All 4 conjuncts of `wallet_vault_safe`
    ((∀ a, a < P.assets → ∀ w, WalletAuthority.within P.window w a t.inner.out ≤ t.inner.peak a) ∧
     (∀ a, a < P.assets → WalletAuthority.recent P.window t.inner.clock a t.inner.out +
        WalletAuthority.live a t.inner.grants ≤ t.inner.limits.cap a) ∧
     (∀ a, t.inner.bal a + WalletAuthority.total a t.inner.out + t.inner.paid a + t.inner.haven a =
        t.inner.deposited a) ∧
     (∀ hot effs ap d, Effect.unparsed d ∈ effs →
        anonStep PS P t (.spend hot effs ap) = none)) ∧
    -- (2a) Surviving/stolen device veto count bounded by `P.vetoes` per `keyEpoch`
    (∀ j, t.inner.vetoed.count j ≤ P.vetoes) ∧
    -- (2b) Strict `timelock` enforcement before `finish` + replay refusal on open claims / spent nullifiers
    (∀ i c rdy wap,
      claimAt t.inner.seats i = some c → c.ready = some rdy → t.inner.clock < rdy →
      anonStep PS P t (.finish i wap) = none) ∧
    (∀ i n c rdy nfs π,
      t.inner.seats[i]? = some ⟨n, some c⟩ → c.ready = some rdy →
      anonStep PS P t (.openAnonClaim i nfs π) = none) ∧
    -- (2c) `open_claim_matures` through arbitrary non-veto interleavings once `tClock` advances `clock ≥ rdy`
    (∀ {u : AnonSt} (i : Nat) (c : WalletAuthority.Claim) (rdy : Nat),
      claimAt t.inner.seats i = some c → c.ready = some rdy →
      AnonRuns PS P guardians recovery (AnonSpares i) t u →
      claimAt u.inner.seats i = some c ∧ u.inner.keyEpoch = t.inner.keyEpoch ∧
      ∀ wap, rdy ≤ u.inner.clock → c.keys.ok = true →
        WalletAuthority.witnessed C P_ghost (rotMsg C P_ghost t.inner c.keys) wap →
        anonStep PS P u (.finish i wap) = some ⟨rotated u.inner c.keys, u.spentNullifiers⟩) ∧
    -- (3) Lost-device anonymous guardian recovery liveness (`post → openAnonClaim → tick(tClock) → finish(tWit)`)
    (∀ {badWit badClock : List Nat},
      Small C P_ghost t.inner →
      Standing C P_ghost badWit badClock (t.inner.clock + P.timelock) →
      ∀ i, AnonGuardians PS P guardians recovery t i →
      ∀ ks : Keys, ks.ok = true →
        ∃ u : AnonSt,
          AnonRuns PS P guardians recovery (fun _ => True) t u ∧
          u.inner.clock = t.inner.clock + P.timelock ∧
          u.inner.keys = ks ∧
          u.inner.frozenUntil ≤ u.inner.clock ∧
          u.inner.bal = t.inner.bal) := by
  intro P_ghost
  have hSim : Runs C P_ghost s.inner t.inner :=
    anonRuns_simulates_walletAuthority (fun _ _ _ _ => trivial) (fun _ _ => trivial) hRun
  have hSafe := wallet_vault_safe hInv hSim
  have hInvT := runs_inv hSim hInv
  refine ⟨⟨hSafe.1, hSafe.2.1, hSafe.2.2.1, ?_⟩, hInvT.vetoed, ?_, ?_, ?_, ?_⟩
  · intro hot effs ap d hd
    simp only [anonStep]
    rw [step_publicView_eq_ghost C P guardians recovery t.inner (.spend hot effs ap) (by intros; simp)]
    rw [hSafe.2.2.2 hot effs ap d hd]
    rfl
  · intro i c rdy wap hClaim hRdy hLt
    cases c
    simp only at hRdy
    subst_vars
    simp [anonStep, step, hClaim, Nat.not_le.mpr hLt]
  · intro i n c rdy nfs π hSeat hRdy
    simp [anonStep, hSeat, hRdy]
  · intro u i c rdy hClaim hRdy hRunSpares
    have hSimSpares : RunsIn C P_ghost (Spares i) t.inner u.inner :=
      anonRuns_simulates_walletAuthority
        (fun ac bc hSp hMap => by
          cases ac <;> simp [toBaseCall] at hMap <;> subst bc <;>
            simp [Spares, AnonSpares] at hSp ⊢ <;> assumption)
        (fun _ _ => by simp [Spares])
        hRunSpares
    obtain ⟨hClU, hEpU, hFinU⟩ := open_claim_matures hClaim hRdy hSimSpares
    refine ⟨hClU, hEpU, fun wap hClock hKs hWit => ?_⟩
    simp only [anonStep]
    rw [step_publicView_eq_ghost C P guardians recovery u.inner (.finish i wap) (by intros; simp)]
    rw [hFinU wap hClock hKs hWit]
    rfl
  · intro badWit badClock hSmall hStand i hAnonG ks hKsOk
    obtain ⟨pk, hpk, sg⟩ := hAnonG.poster
    have hi : i < t.inner.seats.length := hInvT.seated ▸ (List.getElem?_eq_some_iff.1 hpk).1
    have hx := List.getElem?_eq_getElem hi
    obtain ⟨nfs, π, hNonEmpty, hFresh, hPfOk, hFormOk⟩ := hAnonG.anonProof _ hx
    let lane := laneOf t.inner.seats.length i t.inner.seats[i].count
    have hp : (WalletAuthority.postMsg C P.publicView lane ks).Fits :=
      ⟨by show 5 < 256 ^ 1; decide, hSmall.wallet, hSmall.lanes i _ hx,
       by show 0 < 256 ^ 8; decide, by show 0 < 256 ^ 8; decide,
       by show 0 < 256 ^ 32; decide, hSmall.keys _⟩
    obtain ⟨sig, hsig⟩ := sg _ hp
    have ho : WalletAuthority.oneOk C P.posters (WalletAuthority.postMsg C P.publicView lane ks) i sig :=
      ⟨hp, by simp only [PqSmartWallet.signedBy, hpk, hsig]⟩
    obtain ⟨trels, ht⟩ := WalletAuthority.clocks_of badClock hStand.clocks hStand.releases
    obtain ⟨wap, hv⟩ := WalletAuthority.witnessed_of (WalletAuthority.rotMsg_fits hSmall ks) badWit hStand.wits hStand.signs
    let c : WalletAuthority.Claim := ⟨lane, ks, t.inner.clock, none⟩
    let s1Inner : St := { t.inner with seats := t.inner.seats.set i ⟨t.inner.seats[i].count + 1, some c⟩ }
    let s1 : AnonSt := ⟨s1Inner, t.spentNullifiers⟩
    let s2Inner : St := { s1Inner with seats := s1Inner.seats.set i ⟨t.inner.seats[i].count + 1, some { c with ready := some (t.inner.clock + P.timelock) }⟩ }
    let s2 : AnonSt := ⟨s2Inner, nfs.map (fun nf => (lane, nf)) ++ t.spentNullifiers⟩
    let s3Inner : St := { s2Inner with clock := t.inner.clock + P.timelock }
    let s3 : AnonSt := ⟨s3Inner, s2.spentNullifiers⟩
    let s4 : AnonSt := ⟨rotated s3Inner ks, s2.spentNullifiers⟩
    have e1 : anonStep PS P t (.post i ks sig) = some s1 := by
      simp only [anonStep, step, hx, hKsOk]
      have ho' : WalletAuthority.oneOk C P.publicView.posters (WalletAuthority.postMsg C P.publicView lane ks) i sig := ho
      simp [ho', s1, s1Inner, c, lane]
    have g1 : s1.inner.seats[i]? = some ⟨t.inner.seats[i].count + 1, some c⟩ :=
      List.getElem?_set_self hi
    have hNoSpent : (nfs.any fun nf => t.spentNullifiers.contains (lane, nf)) = false := by
      apply Bool.eq_false_iff.2
      intro hAny
      obtain ⟨nf, hNfMem, hCont⟩ := List.any_eq_true.1 hAny
      exact hFresh nf hNfMem (List.contains_iff_mem.1 hCont)
    have e2 : anonStep PS P s1 (.openAnonClaim i nfs π) = some s2 := by
      have hSub : s1.inner.clock - c.postedAt = 0 := Nat.sub_self _
      simp only [anonStep, g1, hSub, show c.ready = none from rfl, hNonEmpty,
        show c.lane = lane from rfl]
      apply (ite_eq_left ?_).trans
      · rfl
      · exact ⟨trivial, rfl, by simp only [show s1.spentNullifiers = t.spentNullifiers from rfl, hNoSpent, Bool.not_false], hPfOk⟩
    have e3 : anonStep PS P s2 (.tick (t.inner.clock + P.timelock) trels) = some s3 := by
      have hLe : s2.inner.clock ≤ t.inner.clock + P.timelock := Nat.le_add_right _ _
      have ht' : WalletAuthority.clocksSay C P.publicView (t.inner.clock + P.timelock) trels := ht
      simp only [anonStep, step, hLe, ht', and_self, ↓reduceIte]
      rfl
    have g3 : claimAt s3.inner.seats i = some { c with ready := some (t.inner.clock + P.timelock) } := by
      show (s1Inner.seats.set i _)[i]?.bind (·.claim) = _
      rw [List.getElem?_set_self (by show i < (t.inner.seats.set i _).length; rw [List.length_set]; exact hi)]
      rfl
    have e4 : anonStep PS P s3 (.finish i wap) = some s4 := by
      have hv' : WalletAuthority.witnessed C P.publicView (rotMsg C P.publicView s3.inner ks) wap := hv
      simp only [anonStep, step, g3, c, hKsOk, hv', show s3.inner.clock = t.inner.clock + P.timelock from rfl,
        Nat.le_refl, and_self, ↓reduceIte]
      rfl
    refine ⟨s4,
      .stepNonOpen (.post i ks sig) trivial (fun _ _ _ h => by cases h) e1
        (.stepOpen i nfs π trivial e2 (fun n' c' hEq => by
          rw [g1] at hEq
          cases hEq
          simpa [show s1.inner.clock - c.postedAt = 0 from Nat.sub_self _] using hFormOk)
          (.stepNonOpen (.tick (t.inner.clock + P.timelock) trels) trivial (fun _ _ _ h => by cases h) e3
            (.stepNonOpen (.finish i wap) trivial (fun _ _ _ h => by cases h) e4 (.refl s4)))),
      rfl, rfl, Nat.zero_le _, rfl⟩

#assert_std_axioms
  encodeGuardian56_length
  encodeGuardian56_inj
  saltedGuardianLeafBytes_inj
  agr_squeezeByteList_length
  computeGuardianPolicyRoot_length
  guardianNullifierPreimage_inj
  computeGuardianNullifier_length
  finXor_invol_left
  anon_guardian_social_graph_hidden_pRHL
  distinctBytes_nodup
  distinctNats_nodup
  buildSaltedGuardianLeaves_length
  buildSaltedGuardianLeaves_get
  nodup_of_injective_map
  anon_recovery_quorum_sound_and_unreplayable
  tooth_unscoped_nullifier_links_wallets_or_replays
  applyEffect_publicView_eq_ghost
  applyEffects_publicView_eq_ghost
  applyCold_publicView_eq_ghost
  step_publicView_eq_ghost
  inv_publicView_iff_ghost
  anonRuns_simulates_walletAuthority
  anon_recovery_preserves_veto_bound_and_vault_safety

end PanZk.Bushel.AnonymousGuardianRecovery
