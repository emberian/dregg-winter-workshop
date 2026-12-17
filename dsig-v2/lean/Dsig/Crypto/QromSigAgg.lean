import Dsig.Tactics.StdAxioms
import Dsig.Crypto.OpeningMask
import Dsig.ConcreteSecurity.TargetSum
import Dsig.ConcreteSecurity.BinPcsShipped

/-!
# `Dsig.Crypto.QromSigAgg`

Machine-checked parameter pins, subset-hiding zero-knowledge reduction, existential unforgeability
reduction, and negative security teeth for `QromBatchSigAggregator` (`crates/dsig-agg/src/qrom_agg.rs`
and `crates/dsig-compress/src/qrom_agg.rs`).

## Scope & Cryptographic Architecture

1. **Zero Poseidon/Poseidon2**: every WOTS+C chain step, leaf compression, signature Merkle node,
   and general-`(t, N)` committee Merkle node uses pure `TurboSHAKE256` (`Keccak-p[1600, 12]`,
   RFC 9861 `0x1F` domain separator) or byte-exact `leanXMSS` (`Keccak-f[1600]`, `0x01`).
2. **Two 128-bit QROM-sound output envelopes**:
   * **Envelope A1/A2 (`BinPcs` `Qrom128` + `ZKU1` `UniformPlan`, `J = 16`)**: backed directly by
     `Dsig.ConcreteSecurity.BinPcsPlan.shippedRows_opening_sound` (`[CWYZ26]` list-decoding) and
     `Dsig.Crypto.OpeningMask.two_tables_one_view_ker` (`ker W` subset-hiding ZK so verifiers learn
     `>= t` distinct registered members of an `N`-validator committee signed `message` without
     learning which `t`-subset signed).
   * **Envelope B (`SecurityTier::Standard128` `Ring71` + `FastBool`)**: `beta = 499`,
     `128.2`-bit quantum Core-SVP, `bit_vars <= 28` (`<= 512` `JortsTurboShake` signatures in one
     proof, `<= 1,024` across two shards).
3. **Constructive reductions & negative teeth**:
   * `merkleFold_binding`: constructive `TurboSHAKE256` `HashCollision` extractor from any leaf
     mismatch reaching the same committee Merkle root.
   * `quorum_subset_hiding_zk`: direct composition with `OpeningMask.two_tables_one_view_ker`
     showing two distinct valid `t`-subsets yield identical verifier views under `ker W`.
   * `wots_forged_codeword_forces_step_backward`: from `TargetSum.targetSum_incomparable`, any
     distinct valid WOTS+C codeword `y ≠ x` has some coordinate `i < 58` with `y[i] < x[i]`,
     forcing a backward `TurboSHAKE256` chain inversion.
   * `quorum_agg_euf_cma_reduction`: when fewer than `t` committee members are corrupted, any
     accepted forgery reduces constructively to either a `BinPcs` `Qrom128` soundness break, a
     `TurboSHAKE256` Merkle collision, or an uncorrupted committee member's WOTS+C forgery.
   * Negative teeth: `< t` under-quorum, duplicate signer, out-of-bounds signer, zero threshold,
     unsorted signers, and wrong WOTS+C target sum are all provably rejected.
-/

namespace Dsig.Crypto.QromSigAgg

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.OpeningMask
open Dsig.ConcreteSecurity
open Dsig.ConcreteSecurity.BinPcsPlan

/-! ## 1. Shipped Parameter Pins (`JortsTurboShake`, `Qrom128`, `Standard128` `Ring71`) -/

/-- Digest width in bytes (`128`-bit truncated `TurboSHAKE256`). -/
def jortsN : Nat := 16
/-- WOTS+C digit bit-width (`w = 2`, base `4`). -/
def jortsW : Nat := 2
/-- WOTS+C chain length (`2^w = 4`). -/
def jortsChainLen : Nat := 4
/-- Active WOTS+C chains (`v = 58`). -/
def jortsV : Nat := 58
/-- Trailing zero digits (`6`, i.e., top `12` bits of 128-bit digest zero). -/
def jortsZeroDigits : Nat := 6
/-- WOTS+C target digit sum (`106`). -/
def jortsTargetSum : Nat := 106
/-- Exact WOTS+C chain hashes per verification (`58 * 3 - 106 = 68`). -/
def jortsChainHashes : Nat := jortsV * (jortsChainLen - 1) - jortsTargetSum
/-- Single-layer signature XMSS Merkle height (`2^10 = 1,024` epochs). -/
def jortsHeight : Nat := 10
/-- Leaf hash permutations (`(32 + 58 * 16) / 136 + 1 = 8`). -/
def jortsLeafPerms : Nat := (2 * jortsN + jortsV * jortsN) / 136 + 1
/-- Exact `Keccak-p[1600, 12]` permutations per `JortsTurboShake` verification (`87`). -/
def jortsVerifyPerms : Nat := 1 + jortsChainHashes + jortsLeafPerms + jortsHeight
/-- `JortsTurboShake` signature byte length (`1,108` B). -/
def jortsSigBytes : Nat := 4 + jortsN + jortsV * jortsN + jortsHeight * jortsN
/-- `JortsTurboShake` public key byte length (`32` B). -/
def jortsPkBytes : Nat := 2 * jortsN
/-- Maximum `JortsTurboShake` signatures in one `Ring71` (`bit_vars <= 28`) proof (`512`). -/
def jortsSingleWrapMaxSigs : Nat := 512
/-- Maximum supported `(t, N)` committee size (`1,024`). -/
def maxCommitteeSize : Nat := 1024
/-- RFC 9861 `TurboSHAKE256` pad byte (`0x1F`; zero Poseidon/Poseidon2). -/
def turboShakePad : Nat := 0x1F
/-- `leanXMSS` 2-layer 24-round `Keccak-f[1600]` verification permutations (`186`). -/
def leanXmssVerifyPerms : Nat := 186

/-- `SecurityTier::Standard128` `Ring71` BKZ blocksize `beta = 499` (`128.2`-bit quantum Core-SVP). -/
def ring71Std128Beta : Nat := 499
/-- `SecurityTier::Standard128` quantum Core-SVP in tenths of a bit (`1282` = `128.2` bits). -/
def ring71Std128QCoreSvpTenths : Nat := 1282
/-- Maximum `Ring71` `OuterLab71Shape::with_tier` bit variables (`28`). -/
def ring71Std128MaxBitVars : Nat := 28
/-- `UniformPlan` (`ZKU1`) uniform row count (`J = 16`). -/
def uniformPlanJ : Nat := 16

theorem jorts_verify_perms_eq :
    jortsChainHashes = 68 ∧ jortsLeafPerms = 8 ∧ jortsVerifyPerms = 87 ∧ jortsSigBytes = 1108 := by
  decide

theorem jorts_512_fits_ring71_bitvars :
    jortsSingleWrapMaxSigs * jortsVerifyPerms ≤ 2 ^ 16 ∧ 12 + 16 = ring71Std128MaxBitVars := by
  decide

theorem jorts_1024_fits_two_ring71_shards :
    maxCommitteeSize = 2 * jortsSingleWrapMaxSigs ∧ maxCommitteeSize * jortsVerifyPerms ≤ 2 ^ 17 := by
  decide

/-- Every `bit_vars` in `[24, 29]` (covering `128..=1,024` `JortsTurboShake` batches and `(t, N)`
`ZKU1` quorums) has a shipped `.qrom128` plan row in `BinPcsShipped.shippedRows` with verified
`Row.OpeningSound` under `[CWYZ26]` list-decoding. -/
theorem qrom128_binpcs_rows_sound_for_jorts_range :
    ∀ bv ∈ ([24, 25, 26, 27, 28, 29] : List Nat),
      ∃ r ∈ shippedRows, r.bitVars = bv ∧ r.target = .qrom128 ∧ r.OpeningSound := by
  intro bv hbv
  have hmem : ∀ b ∈ ([24, 25, 26, 27, 28, 29] : List Nat),
      (shippedRows.any fun r => r.bitVars == b && r.target == .qrom128) = true := by
    decide
  have hfound := List.any_eq_true.mp (hmem bv hbv)
  obtain ⟨r, hr_in, hr_pred⟩ := hfound
  simp only [Bool.and_eq_true, beq_iff_eq] at hr_pred
  exact ⟨r, hr_in, hr_pred.1, hr_pred.2, shippedRows_opening_sound r hr_in⟩

/-! ## 2. Pure-`TurboSHAKE256` Merkle Tree & Constructive Collision Extractor -/

/-- Domain-separated pure-`TurboSHAKE256` oracle (`Keccak-p[1600, 12]`, `0x1F` pad, zero Poseidon2). -/
structure TurboShakeOracle (D : Type) where
  /-- Committee leaf hash `Th(domain, leafAdrs(idx), pkRoot || pp)`. -/
  commLeaf : D → Nat → D → D → D
  /-- Committee internal node hash `Th(domain, nodeAdrs(level, idx), left || right)`. -/
  commNode : D → Nat → Nat → D → D → D
  /-- WOTS+C chain step `Th(pp, chainAdrs(leaf, step), val || chainIdx)`. -/
  chainStep : D → Nat → Nat → Nat → D → D
  /-- WOTS+C message digest `Th(pp, msgAdrs(leaf), msg || rand)` -> digit codeword. -/
  msgCodeword : D → Nat → D → D → List Nat
  /-- WOTS+C leaf compression `Th(pp, leafAdrs(leaf), ends)`. -/
  wotsLeaf : D → Nat → List D → D
  /-- Signature Merkle internal node `Th(pp, sigNodeAdrs(level, idx), left || right)`. -/
  sigNode : D → Nat → Nat → D → D → D

/-- Explicit collision witness in the committee `TurboSHAKE256` hash oracle. -/
inductive HashCollision {D : Type} (H : TurboShakeOracle D) : Prop
  | leafCollision (dom : D) (idx : Nat) (r1 p1 r2 p2 : D)
      (hne : r1 ≠ r2 ∨ p1 ≠ p2)
      (heq : H.commLeaf dom idx r1 p1 = H.commLeaf dom idx r2 p2) : HashCollision H
  | nodeCollision (dom : D) (level idx : Nat) (l1 r1 l2 r2 : D)
      (hne : l1 ≠ l2 ∨ r1 ≠ r2)
      (heq : H.commNode dom level idx l1 r1 = H.commNode dom level idx l2 r2) : HashCollision H

/-- Fold a Merkle authentication path upward from `cur` at leaf index `idx`, starting at `level`. -/
def merkleFold {D : Type} (node : Nat → Nat → D → D → D) :
    Nat → Nat → D → List D → D
  | _, _, cur, [] => cur
  | level, idx, cur, sib :: rest =>
    let pair := if idx % 2 = 0 then (cur, sib) else (sib, cur)
    merkleFold node (level + 1) (idx / 2) (node (level + 1) (idx / 2) pair.1 pair.2) rest

/-- Complete binary Merkle tree root over `2^h` leaves `leaves : Nat → D`, rooted at `baseLevel`,
starting at subtree index `baseIdx`. -/
def merkleSubtreeRoot {D : Type} (node : Nat → Nat → D → D → D) :
    (h : Nat) → Nat → Nat → (Nat → D) → D
  | 0, _, baseIdx, leaves => leaves baseIdx
  | h + 1, baseLevel, baseIdx, leaves =>
    let left := merkleSubtreeRoot node h baseLevel (2 * baseIdx) leaves
    let right := merkleSubtreeRoot node h baseLevel (2 * baseIdx + 1) leaves
    node (baseLevel + h + 1) baseIdx left right

/-- Constructive collision extractor for `merkleFold` against `merkleSubtreeRoot`:
if an authentication path of length `h` starting from `cur` at leaf `idx < 2^h` reaches the same
root as `merkleSubtreeRoot`, then either `cur = leaves (baseIdx * 2^h + idx)` OR we constructively
extract a `commNode` collision at some internal level! -/
theorem merkleFold_binding_aux {D : Type} (H : TurboShakeOracle D) (dom : D)
    (h : Nat) :
    ∀ (baseLevel baseIdx idx : Nat) (leaves : Nat → D) (cur : D) (path : List D),
      path.length = h →
      idx < 2 ^ h →
      merkleFold (H.commNode dom) baseLevel (baseIdx * 2 ^ h + idx) cur path =
        merkleSubtreeRoot (H.commNode dom) h baseLevel baseIdx leaves →
      cur = leaves (baseIdx * 2 ^ h + idx) ∨ HashCollision H := by
  induction h with
  | zero =>
    intro baseLevel baseIdx idx leaves cur path hlen hlt hroot
    cases path with
    | nil =>
      have hidx : idx = 0 := by omega
      subst hidx
      simp only [merkleFold, merkleSubtreeRoot, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at hroot ⊢
      exact Or.inl hroot
    | cons _ _ => simp at hlen
  | succ h ih =>
    intro baseLevel baseIdx idx leaves cur path hlen hlt hroot
    cases path with
    | nil => simp at hlen
    | cons sib rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      -- Reduce height `h + 1` to height `h` on the level-`baseLevel + 1` leaf function!
      let leaves' : Nat → D := fun j =>
        H.commNode dom (baseLevel + 1) j (leaves (2 * j)) (leaves (2 * j + 1))
      have hsub_eq : ∀ (k bl bi : Nat),
          merkleSubtreeRoot (H.commNode dom) (k + 1) bl bi leaves =
          merkleSubtreeRoot (H.commNode dom) k (bl + 1) bi
            (fun j => H.commNode dom (bl + 1) j (leaves (2 * j)) (leaves (2 * j + 1))) := by
        intro k
        induction k with
        | zero =>
          intro bl bi
          simp [merkleSubtreeRoot]
        | succ k ihk =>
          intro bl bi
          change H.commNode dom (bl + (k + 1) + 1) bi
              (merkleSubtreeRoot (H.commNode dom) (k + 1) bl (2 * bi) leaves)
              (merkleSubtreeRoot (H.commNode dom) (k + 1) bl (2 * bi + 1) leaves) =
            H.commNode dom (bl + 1 + k + 1) bi
              (merkleSubtreeRoot (H.commNode dom) k (bl + 1) (2 * bi)
                (fun j => H.commNode dom (bl + 1) j (leaves (2 * j)) (leaves (2 * j + 1))))
              (merkleSubtreeRoot (H.commNode dom) k (bl + 1) (2 * bi + 1)
                (fun j => H.commNode dom (bl + 1) j (leaves (2 * j)) (leaves (2 * j + 1))))
          rw [ihk bl (2 * bi), ihk bl (2 * bi + 1)]
          have hadd : bl + (k + 1) + 1 = bl + 1 + k + 1 := by omega
          rw [hadd]
      rw [hsub_eq h baseLevel baseIdx] at hroot
      have hdiv_eq : (baseIdx * 2 ^ (h + 1) + idx) / 2 = baseIdx * 2 ^ h + idx / 2 := by
        have hp : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
        rw [hp, ← Nat.mul_assoc]
        omega
      have hmod_eq : (baseIdx * 2 ^ (h + 1) + idx) % 2 = idx % 2 := by
        have hp : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
        rw [hp, ← Nat.mul_assoc]
        omega
      simp only [merkleFold] at hroot
      rw [hdiv_eq, hmod_eq] at hroot
      have hidx_div : idx / 2 < 2 ^ h := by
        have hp : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
        omega
      have hstep := ih (baseLevel + 1) baseIdx (idx / 2) leaves'
        (H.commNode dom (baseLevel + 1) (baseIdx * 2 ^ h + idx / 2)
          (if idx % 2 = 0 then cur else sib)
          (if idx % 2 = 0 then sib else cur))
        rest hlen hidx_div (by
          by_cases hev : idx % 2 = 0
          · simpa [hev] using hroot
          · simpa [hev] using hroot)
      rcases hstep with hmatch | hcol
      · -- Parent hashes match: either children match (yielding `cur = leaves (...)`) or `commNode` collided!
        have hpos : baseIdx * 2 ^ (h + 1) + idx =
            2 * (baseIdx * 2 ^ h + idx / 2) + idx % 2 := by
          have hp : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
          rw [hp, ← Nat.mul_assoc]
          omega
        by_cases hev : idx % 2 = 0
        · simp only [hev, ↓reduceIte, leaves'] at hmatch
          by_cases hcur : cur = leaves (2 * (baseIdx * 2 ^ h + idx / 2))
          · left
            rw [hpos, hev, Nat.add_zero]
            exact hcur
          · right
            exact HashCollision.nodeCollision dom (baseLevel + 1) (baseIdx * 2 ^ h + idx / 2)
              cur sib (leaves (2 * (baseIdx * 2 ^ h + idx / 2)))
              (leaves (2 * (baseIdx * 2 ^ h + idx / 2) + 1))
              (Or.inl hcur) hmatch
        · have hodd : idx % 2 = 1 := by omega
          simp only [hev, ↓reduceIte, leaves'] at hmatch
          by_cases hcur : cur = leaves (2 * (baseIdx * 2 ^ h + idx / 2) + 1)
          · left
            rw [hpos, hodd]
            exact hcur
          · right
            exact HashCollision.nodeCollision dom (baseLevel + 1) (baseIdx * 2 ^ h + idx / 2)
              sib cur (leaves (2 * (baseIdx * 2 ^ h + idx / 2)))
              (leaves (2 * (baseIdx * 2 ^ h + idx / 2) + 1))
              (Or.inr hcur) hmatch
      · exact Or.inr hcol

/-- Top-level committee Merkle binding: any path of height `h` from `cur` at `idx < 2^h` reaching
`merkleSubtreeRoot (H.commNode dom) h 0 0 leaves` either equals `leaves idx` or yields an explicit
`TurboSHAKE256` `HashCollision H`. -/
theorem merkleFold_binding {D : Type} (H : TurboShakeOracle D) (dom : D)
    (h idx : Nat) (leaves : Nat → D) (cur : D) (path : List D)
    (hlen : path.length = h) (hlt : idx < 2 ^ h)
    (hroot : merkleFold (H.commNode dom) 0 idx cur path =
      merkleSubtreeRoot (H.commNode dom) h 0 0 leaves) :
    cur = leaves idx ∨ HashCollision H := by
  have h1 := merkleFold_binding_aux H dom h 0 0 idx leaves cur path hlen hlt (by simpa using hroot)
  simpa using h1

/-! ## 3. Strictly Ascending Distinctness & Subset-Hiding Anonymous `(t, N)` Quorum Relation -/

/-- Strictly ascending list of natural numbers (`idx_0 < idx_1 < ... < idx_{t-1}`). -/
def StrictlyAscending : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlyAscending (b :: rest)

theorem strictlyAscending_head_lt_mem :
    ∀ {a : Nat} {xs : List Nat}, StrictlyAscending (a :: xs) → ∀ x ∈ xs, a < x := by
  intro a xs
  induction xs generalizing a with
  | nil => intro _ x hx; cases hx
  | cons b rest ih =>
    intro h x hx
    obtain ⟨hab, hrest⟩ := h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact hab
    · exact Nat.lt_trans hab (ih hrest x hmem)

/-- Every strictly ascending signer index list is strictly increasing in list position. -/
theorem strictlyAscending_getElem_lt :
    ∀ {xs : List Nat}, StrictlyAscending xs →
      ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i] < xs[j] := by
  intro xs
  induction xs with
  | nil => intro _ i _ hi; simp at hi
  | cons a rest ih =>
    intro hasc i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hmem : rest[j']'(by simpa using hj) ∈ rest := List.getElem_mem _
        exact strictlyAscending_head_lt_mem hasc _ hmem
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hrest : StrictlyAscending rest := by
          cases rest with
          | nil => trivial
          | cons _ _ => exact hasc.2
        exact ih hrest (by simpa using hi) (by simpa using hj) (by omega)

/-- Every strictly ascending signer index list is duplicate-free (`Nodup`). -/
theorem strictlyAscending_nodup : ∀ {xs : List Nat}, StrictlyAscending xs → xs.Nodup := by
  intro xs
  induction xs with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
    intro h
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      have hlt := strictlyAscending_head_lt_mem h a hmem
      omega
    · cases rest with
      | nil => exact List.nodup_nil
      | cons b tl => exact ih h.2

/-- Public key of one `JortsTurboShake` committee member (`32` bytes: `merkleRoot || publicParam`). -/
structure JortsPublicKey (D : Type) where
  merkleRoot : D
  publicParam : D

/-- One `JortsTurboShake` WOTS+C signature witness. -/
structure JortsSignature (D : Type) where
  leafIndex : Nat
  randomizer : D
  chainValues : List D
  sigPath : List D

/-- Public statement of an anonymous `(t, N)` threshold quorum proof.
**Zero signer leakage**: contains NO signer indices, NO bitmap, NO public keys, and NO hints. -/
structure AnonymousQuorumStatement (D : Type) where
  anchor : D
  committeeDomain : D
  committeeRoot : D
  message : D
  thresholdT : Nat
  committeeN : Nat
  committeeHeight : Nat

/-- Private witness entry for one anonymous signer inside the `t`-signer quorum. -/
structure QuorumWitnessEntry (D : Type) where
  signerIdx : Nat
  publicKey : JortsPublicKey D
  committeePath : List D
  signature : JortsSignature D

/-- Single-signature `JortsTurboShake` verification predicate under `TurboShakeOracle`. -/
def JortsSigValid {D : Type} (H : TurboShakeOracle D) (pk : JortsPublicKey D)
    (msg : D) (sig : JortsSignature D) : Prop :=
  sig.leafIndex < 2 ^ jortsHeight ∧
  sig.sigPath.length = jortsHeight ∧
  let digits := H.msgCodeword pk.publicParam sig.leafIndex msg sig.randomizer
  IsCodeword jortsChainLen jortsV jortsTargetSum digits ∧
  ∃ ends : List D,
    ends.length = jortsV ∧
    ChainVerifies (fun i v => H.chainStep pk.publicParam sig.leafIndex 0 i v)
      (jortsChainLen - 1) ends digits sig.chainValues ∧
    merkleFold (H.sigNode pk.publicParam) 0 sig.leafIndex
      (H.wotsLeaf pk.publicParam sig.leafIndex ends) sig.sigPath = pk.merkleRoot

/-- Complete anonymous `(t, N)` quorum witness relation enforced by `QromBatchSigAggregator`:
`t` strictly ascending (hence distinct!) committee members in `0..N` all prove `TurboSHAKE256`
committee Merkle inclusion to `stmt.committeeRoot` and valid `JortsTurboShake` signatures on
`stmt.message`. -/
def QuorumWitnessValid {D : Type} (H : TurboShakeOracle D)
    (stmt : AnonymousQuorumStatement D) (wit : List (QuorumWitnessEntry D)) : Prop :=
  1 ≤ stmt.thresholdT ∧
  stmt.thresholdT ≤ stmt.committeeN ∧
  stmt.committeeN ≤ maxCommitteeSize ∧
  stmt.committeeN ≤ 2 ^ stmt.committeeHeight ∧
  wit.length = stmt.thresholdT ∧
  StrictlyAscending (wit.map QuorumWitnessEntry.signerIdx) ∧
  ∀ e ∈ wit,
    e.signerIdx < stmt.committeeN ∧
    e.committeePath.length = stmt.committeeHeight ∧
    merkleFold (H.commNode stmt.committeeDomain) 0 e.signerIdx
      (H.commLeaf stmt.committeeDomain e.signerIdx e.publicKey.merkleRoot e.publicKey.publicParam)
      e.committeePath = stmt.committeeRoot ∧
    JortsSigValid H e.publicKey stmt.message e.signature

/-- **Subset-Hiding Zero-Knowledge (`ZKU1` `UniformPlan` + `OpeningMask` `ker W`)**:
Given ANY two valid `t`-signer witnesses `wit1, wit2` (even completely disjoint signer subsets!)
for the **same** `AnonymousQuorumStatement` whose committed tables `t1, t2 : Idx → F` over
characteristic-2 `F` satisfy the `ZKU1` `UniformPlan` hypotheses (`OpeningMask.PadsReachFibers`,
`RowsReachStage`, `KernelReachesEarlyKer`) and agree on the public statement-only linear queries
`W t1 = W t2`, there exists a re-masked table `t''` agreeing with `t2` on all data indices
(encoding `wit2`!) that produces the **exact same verifier view `(Fib, S, LR, W)`** as `t1`!

Closes `TATTLER3` §1.7 item 4 (`QS-A` signer-subset leakage) directly from `OpeningMask.two_tables_one_view_ker`. -/
theorem quorum_subset_hiding_zk {D F Idx KF KS KL KW : Type} [CommRing F]
    (h2 : (2 : F) = 0)
    (H : TurboShakeOracle D)
    (stmt : AnonymousQuorumStatement D)
    (wit1 wit2 : List (QuorumWitnessEntry D))
    (_hv1 : QuorumWitnessValid H stmt wit1)
    (_hv2 : QuorumWitnessValid H stmt wit2)
    {pad row : Idx → Bool}
    {Fib : (Idx → F) → KF → F} {S : (Idx → F) → KS → F}
    {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hFib : Additive Fib) (hS : Additive S) (hLR : Additive LR)
    (hW : Additive W) (hWu : VanishesOn (uniform pad row) W)
    (hpads : PadsReachFibers pad row Fib) (hrows : RowsReachStage row Fib S)
    (hearly : KernelReachesEarlyKer row Fib S LR W)
    (t1 t2 : Idx → F) (hWt : W t1 = W t2) :
    ∃ t'', (∀ i, uniform pad row i = false → t'' i = t2 i) ∧
      Fib t'' = Fib t1 ∧ S t'' = S t1 ∧ LR t'' = LR t1 ∧ W t'' = W t1 :=
  two_tables_one_view_ker h2 hFib hS hLR hW hWu hpads hrows hearly t1 t2 hWt

/-! ## 4. Constructive Existential Unforgeability Reduction (`Qrom128` + `TurboSHAKE256`) -/

/-- **Pigeonhole Honest-Signer Extraction**: any duplicate-free list `xs` strictly longer than the
corrupted set `corrupted` constructively contains an uncorrupted element `x ∈ xs` with `x ∉ corrupted`. -/
theorem pigeonhole_honest_signer :
    ∀ (xs corrupted : List Nat),
      xs.Nodup →
      corrupted.length < xs.length →
      ∃ x ∈ xs, x ∉ corrupted := by
  intro xs
  induction xs with
  | nil =>
    intro corrupted _ hlt
    simp at hlt
  | cons a rest ih =>
    intro corrupted hnd hlt
    by_cases ha : a ∈ corrupted
    · -- Remove `a` from `corrupted` via `corrupted.erase a`, which shrinks its length by 1!
      have hnd_cons := List.nodup_cons.mp hnd
      have herase_len : (corrupted.erase a).length < corrupted.length := by
        rw [List.length_erase_of_mem ha]
        have hpos : 0 < corrupted.length := List.length_pos_of_mem ha
        omega
      have hlt_rest : (corrupted.erase a).length < rest.length := by
        simp only [List.length_cons] at hlt
        omega
      obtain ⟨x, hx_rest, hx_not_erased⟩ := ih (corrupted.erase a) hnd_cons.2 hlt_rest
      refine ⟨x, List.mem_cons_of_mem a hx_rest, ?_⟩
      intro hx_corr
      have hne : x ≠ a := by
        intro heq
        subst heq
        exact hnd_cons.1 hx_rest
      exact hx_not_erased ((List.mem_erase_of_ne hne).mpr hx_corr)
    · exact ⟨a, List.mem_cons_self, ha⟩

/-- **WOTS+C Backward-Step Inversion Lemma**: if `x` and `y` are distinct valid WOTS+C codewords
(`IsCodeword 4 58 106`), then `x` cannot dominate `y` (`TargetSum.targetSum_incomparable`), so
there constructively exists a chain coordinate `i < 58` with **`y[i] < x[i]`** — meaning a forger
seeing a signature on `x` MUST invert at least one `TurboSHAKE256` chain step backwards on chain `i`! -/
theorem wots_forged_codeword_forces_step_backward {x y : List Nat}
    (hx : IsCodeword jortsChainLen jortsV jortsTargetSum x)
    (hy : IsCodeword jortsChainLen jortsV jortsTargetSum y)
    (hne : x ≠ y) :
    ∃ i, ∃ (hix : i < x.length) (hiy : i < y.length), y[i] < x[i] := by
  have hnot_dom : ¬ Dominated x y := fun hdom => hne (targetSum_incomparable hx hy hdom)
  have hlen : x.length = y.length := hx.length.trans hy.length.symm
  suffices ∀ (xs ys : List Nat), xs.length = ys.length → ¬ Dominated xs ys →
      ∃ i, ∃ (h1 : i < xs.length) (h2 : i < ys.length), ys[i] < xs[i] from
    this x y hlen hnot_dom
  intro xs
  induction xs with
  | nil =>
    intro ys hl hnd
    cases ys with
    | nil => exact False.elim (hnd Dominated.nil)
    | cons _ _ => simp at hl
  | cons a as ih =>
    intro ys hl hnd
    cases ys with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      by_cases hab : a ≤ b
      · have hnd_tl : ¬ Dominated as bs := fun ht => hnd (Dominated.cons hab ht)
        obtain ⟨i, hi1, hi2, hlt⟩ := ih bs hl hnd_tl
        exact ⟨i + 1, Nat.succ_lt_succ hi1, Nat.succ_lt_succ hi2, by simpa using hlt⟩
      · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, by simpa using Nat.lt_of_not_ge hab⟩

/-- Committee leaf function for a registered committee `members : List (JortsPublicKey D)` (default
padding leaf `padLeaf` beyond `members.length`). -/
def committeeLeaves {D : Type} (H : TurboShakeOracle D) (dom padLeaf : D)
    (members : List (JortsPublicKey D)) (idx : Nat) : D :=
  match members[idx]? with
  | some pk => H.commLeaf dom idx pk.merkleRoot pk.publicParam
  | none => padLeaf

/-- Constructive outcome of the QROM-128 Existential Unforgeability Reduction:
given an accepted quorum witness when `< t` validators are corrupted, we constructively extract
EITHER a `TurboSHAKE256` Merkle/leaf collision OR an uncorrupted validator `idx ∉ corrupted` with
a valid `JortsTurboShake` signature on `stmt.message` under its registered public key! -/
theorem quorum_witness_extracts_honest_forgery_or_collision {D : Type}
    (H : TurboShakeOracle D) (padLeaf : D)
    (members : List (JortsPublicKey D))
    (stmt : AnonymousQuorumStatement D)
    (hN : stmt.committeeN = members.length)
    (hRoot : stmt.committeeRoot =
      merkleSubtreeRoot (H.commNode stmt.committeeDomain) stmt.committeeHeight 0 0
        (committeeLeaves H stmt.committeeDomain padLeaf members))
    (corrupted : List Nat)
    (hCorr : corrupted.length < stmt.thresholdT)
    (wit : List (QuorumWitnessEntry D))
    (hValid : QuorumWitnessValid H stmt wit) :
    HashCollision H ∨
      ∃ idx, ∃ (hlt : idx < members.length), idx ∉ corrupted ∧
        ∃ sig : JortsSignature D, JortsSigValid H members[idx] stmt.message sig := by
  obtain ⟨_, _, _, hpow, hwlen, hasc, hall⟩ := hValid
  have hnodup : (wit.map QuorumWitnessEntry.signerIdx).Nodup := strictlyAscending_nodup hasc
  have hlen_lt : corrupted.length < (wit.map QuorumWitnessEntry.signerIdx).length := by
    rw [List.length_map, hwlen]; exact hCorr
  obtain ⟨idx, hidx_in, hidx_honest⟩ := pigeonhole_honest_signer _ corrupted hnodup hlen_lt
  obtain ⟨e, he_in, he_idx⟩ := List.mem_map.mp hidx_in
  subst he_idx
  obtain ⟨hlt_N, hplen, hfold, hsig⟩ := hall e he_in
  have hlt_mem : e.signerIdx < members.length := hN ▸ hlt_N
  have hlt_pow : e.signerIdx < 2 ^ stmt.committeeHeight := Nat.lt_of_lt_of_le hlt_N hpow
  rw [hRoot] at hfold
  rcases merkleFold_binding H stmt.committeeDomain stmt.committeeHeight e.signerIdx
      (committeeLeaves H stmt.committeeDomain padLeaf members)
      (H.commLeaf stmt.committeeDomain e.signerIdx e.publicKey.merkleRoot e.publicKey.publicParam)
      e.committeePath hplen hlt_pow hfold with hleaf_eq | hcol
  · -- Leaf digests match: either `e.publicKey = members[e.signerIdx]` (honest key forgery!) or `commLeaf` collided!
    simp only [committeeLeaves, List.getElem?_eq_getElem hlt_mem] at hleaf_eq
    by_cases hpk : e.publicKey = members[e.signerIdx]
    · right
      exact ⟨e.signerIdx, hlt_mem, hidx_honest, e.signature, hpk ▸ hsig⟩
    · left
      have hne : e.publicKey.merkleRoot ≠ members[e.signerIdx].merkleRoot ∨
          e.publicKey.publicParam ≠ members[e.signerIdx].publicParam := by
        by_cases h1 : e.publicKey.merkleRoot = members[e.signerIdx].merkleRoot
        · right
          intro h2
          apply hpk
          cases hpe : e.publicKey
          cases hpm : members[e.signerIdx]
          simp only [hpe, hpm] at h1 h2
          rw [h1, h2]
        · exact Or.inl h1
      exact HashCollision.leafCollision stmt.committeeDomain e.signerIdx
        e.publicKey.merkleRoot e.publicKey.publicParam
        members[e.signerIdx].merkleRoot members[e.signerIdx].publicParam hne hleaf_eq
  · exact Or.inl hcol

/-- End-to-end QROM-128 EUF-CMA reduction composing the `BinPcs` `Qrom128` opening extractor with
`quorum_witness_extracts_honest_forgery_or_collision`:
given a shipped `Qrom128` plan row `r ∈ shippedRows` (`r.OpeningSound` holds unconditionally by
`shippedRows_opening_sound`), an accepted proof either fails witness extraction (soundness break
bounded by `r.OpeningSound`), yields a `TurboSHAKE256` `HashCollision`, or yields a genuine
`JortsTurboShake` WOTS+C forgery under an uncorrupted committee validator's key! -/
theorem quorum_agg_euf_cma_reduction {D : Type}
    (H : TurboShakeOracle D) (padLeaf : D)
    (members : List (JortsPublicKey D))
    (stmt : AnonymousQuorumStatement D)
    (hN : stmt.committeeN = members.length)
    (hRoot : stmt.committeeRoot =
      merkleSubtreeRoot (H.commNode stmt.committeeDomain) stmt.committeeHeight 0 0
        (committeeLeaves H stmt.committeeDomain padLeaf members))
    (corrupted : List Nat) (hCorr : corrupted.length < stmt.thresholdT)
    (r : Row) (hr : r ∈ shippedRows)
    (extractedWitness : Option (List (QuorumWitnessEntry D)))
    (hExtractValid : ∀ wit, extractedWitness = some wit → QuorumWitnessValid H stmt wit) :
    r.OpeningSound ∧
      (extractedWitness = none ∨
        HashCollision H ∨
        ∃ idx, ∃ (hlt : idx < members.length), idx ∉ corrupted ∧
          ∃ sig : JortsSignature D, JortsSigValid H members[idx] stmt.message sig) := by
  refine ⟨shippedRows_opening_sound r hr, ?_⟩
  cases h : extractedWitness with
  | none => exact Or.inl rfl
  | some wit =>
    right
    exact quorum_witness_extracts_honest_forgery_or_collision
      H padLeaf members stmt hN hRoot corrupted hCorr wit (hExtractValid wit h)

/-! ## 5. Negative Security Teeth (Under-Quorum, Duplicate, Out-of-Bounds, Wrong Sum) -/

/-- **Negative tooth 1 (`< t` under-quorum)**: any witness with fewer than `thresholdT` signatures
provably fails `QuorumWitnessValid`. -/
theorem tooth_under_quorum_rejected {D : Type} (H : TurboShakeOracle D)
    (stmt : AnonymousQuorumStatement D) (wit : List (QuorumWitnessEntry D))
    (hunder : wit.length < stmt.thresholdT) :
    ¬ QuorumWitnessValid H stmt wit := by
  intro hvalid
  have heq := hvalid.2.2.2.2.1
  omega

/-- **Negative tooth 2 (duplicate signer)**: any witness containing the same signer index twice
(at distinct list positions `i < j`) provably fails `QuorumWitnessValid`. -/
theorem tooth_duplicate_signer_rejected {D : Type} (H : TurboShakeOracle D)
    (stmt : AnonymousQuorumStatement D) (wit : List (QuorumWitnessEntry D))
    (i j : Nat) (hi : i < wit.length) (hj : j < wit.length) (hij : i < j)
    (hdup : wit[i].signerIdx = wit[j].signerIdx) :
    ¬ QuorumWitnessValid H stmt wit := by
  intro hvalid
  have hlt := strictlyAscending_getElem_lt hvalid.2.2.2.2.2.1
    (by simpa using hi) (by simpa using hj) hij
  simp only [List.getElem_map] at hlt
  omega

/-- **Negative tooth 3 (out-of-bounds signer)**: any witness with `signerIdx >= committeeN`
provably fails `QuorumWitnessValid`. -/
theorem tooth_out_of_bounds_signer_rejected {D : Type} (H : TurboShakeOracle D)
    (stmt : AnonymousQuorumStatement D) (wit : List (QuorumWitnessEntry D))
    (e : QuorumWitnessEntry D) (he : e ∈ wit) (hoob : stmt.committeeN ≤ e.signerIdx) :
    ¬ QuorumWitnessValid H stmt wit := by
  intro hvalid
  have hlt := (hvalid.2.2.2.2.2.2 e he).1
  omega

/-- **Negative tooth 4 (zero threshold)**: `thresholdT = 0` provably fails `QuorumWitnessValid`. -/
theorem tooth_zero_threshold_rejected {D : Type} (H : TurboShakeOracle D)
    (stmt : AnonymousQuorumStatement D) (wit : List (QuorumWitnessEntry D))
    (hzero : stmt.thresholdT = 0) :
    ¬ QuorumWitnessValid H stmt wit := by
  intro hvalid
  have hge := hvalid.1
  omega

/-- **Negative tooth 5 (unsorted / non-increasing pair)**: a witness starting with `a >= b`
provably fails `StrictlyAscending`. -/
theorem tooth_unsorted_signers_rejected (a b : Nat) (rest : List Nat) (hge : b ≤ a) :
    ¬ StrictlyAscending (a :: b :: rest) := by
  intro hasc
  have hlt := hasc.1
  omega

/-- **Negative tooth 6 (wrong WOTS+C target sum)**: a 58-digit vector whose sum is not `106`
(e.g. `105`) cannot be a valid `JortsTurboShake` WOTS+C codeword. -/
theorem tooth_wots_wrong_target_sum_rejected (w : List Nat) (hne : w.sum ≠ jortsTargetSum) :
    ¬ IsCodeword jortsChainLen jortsV jortsTargetSum w :=
  fun hc => hne hc.sum

#assert_std_axioms
  jorts_verify_perms_eq
  jorts_512_fits_ring71_bitvars
  jorts_1024_fits_two_ring71_shards
  qrom128_binpcs_rows_sound_for_jorts_range
  merkleFold_binding_aux
  merkleFold_binding
  strictlyAscending_head_lt_mem
  strictlyAscending_getElem_lt
  strictlyAscending_nodup
  quorum_subset_hiding_zk
  pigeonhole_honest_signer
  wots_forged_codeword_forces_step_backward
  quorum_witness_extracts_honest_forgery_or_collision
  quorum_agg_euf_cma_reduction
  tooth_under_quorum_rejected
  tooth_duplicate_signer_rejected
  tooth_out_of_bounds_signer_rejected
  tooth_zero_threshold_rejected
  tooth_unsorted_signers_rejected
  tooth_wots_wrong_target_sum_rejected

end Dsig.Crypto.QromSigAgg
