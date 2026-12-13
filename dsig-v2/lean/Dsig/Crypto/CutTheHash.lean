import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CountingGame
import Dsig.Emit.TurboShake

/-! # `Dsig.Crypto.CutTheHash` — General-`(t, N)` Pure-Keccak `Cut-the-Hash` & `BeltLatch` Formalization

Mechanizes the three core security and correctness guarantees of `dsig-realcrypto::cut_the_hash`
for arbitrary `(t, N)` committees (`1 ≤ t ≤ N`, never hardcoded to 2-of-3):

1. **Abort Zero-Leakage (`cutTheHash_abort_zero_secret_leakage`)**:
   Before `OpenPermit` is granted, every output wire `x` is masked by a fresh uniform secret pad `r`
   and every MAC tag `W_p` is blinded by a fresh zero-shared pad `z_p`. Whenever any party aborts
   or fails MAC verification prior to chain-start release, we exhibit an explicit involution on the
   honest party's uniform coins proving **exact statistical distance `SD = 0`** across all finite
   distinguishers `D` (`natAbsDiff (countAbortView sk₀ ...) (countAbortView sk₁ ...) = 0`).
2. **General-`(t, N)` `BeltLatch` Disjoint Leases (`beltLatch_disjoint_leases_under_byzantine_minority`)**:
   For ANY `N, t, f : Nat` satisfying quorum intersection `2 * t > N + f`, any two distinct
   quorum-certified `LeafLease`s intersect at an honest signer (by constructive `qsum` counting)
   and therefore have **strictly disjoint leaf intervals** `I₁ ∩ I₂ = ∅`.
3. **Byte-for-Byte Threshold Signature Identity (`cutTheHash_jorts_signature_identical`)**:
   Executing the pure-Keccak `Cut-the-Hash` threshold protocol on any valid `(t, N)` Shamir/XOR
   sharing of `(SK.seed, SK.prf)` yields a `JortsKeccak` signature **byte-for-byte identical** to
   single-signer `jortsSign(reconstruct sk, msg)`.
4. **Negative Teeth**:
   - `tooth_beltLatch_split_brain_when_2t_le_N_plus_f`: explicit parametric counterexample showing
     overlapping leaf leases whenever `2 * t ≤ N + f` (all honest signers obey monotonicity!).
   - `tooth_malformed_mac_share_triggers_abort`: any non-zero MAC share perturbation `δ ≠ 0`
     forces `CeremonyOutcome.aborted` before any chain start is opened.
   - `tooth_unblinded_early_open_leaks_secret`: dropping the pre-open blinding barrier yields
     maximal distinguishing gap (`= 2^w`) between two secrets.
-/

namespace Dsig.Crypto.CutTheHash

open Dsig.Prelude.CountingGame
open Dsig.Emit

set_option autoImplicit false

/-! ## 1. Exact Finite Counting Bijection & Abort Zero-Leakage (`SD = 0`) -/

/-- Sum over a finite product domain `Fin n₁ × Fin n₂`. -/
def qsum2 (n₁ n₂ : Nat) (f : Fin n₁ → Fin n₂ → Nat) : Nat :=
  qsum n₁ fun i => qsum n₂ fun j => f i j

/-- Auxiliary: swapping two indices inside a `qsum` leaves the sum invariant; more generally, any
    involution `σ : Fin n → Fin n` (`σ (σ i) = i`) preserves `qsum`. -/
private theorem qsum_split_at :
    ∀ (n : Nat) (k : Fin n) (f : Fin n → Nat),
      qsum n f = f k + qsum n (fun i => if i = k then 0 else f i)
  | 0, k, _ => nomatch k
  | n + 1, k, f => by
    by_cases hk : k = Fin.last n
    · subst hk
      simp only [qsum_succ, ↓reduceIte, Nat.add_zero]
      have hCong : qsum n (fun i => f i.castSucc) =
          qsum n (fun i => if i.castSucc = Fin.last n then 0 else f i.castSucc) := by
        apply qsum_congr
        intro i
        have hne : i.castSucc ≠ Fin.last n := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.last] at hv
          exact Nat.ne_of_lt i.isLt hv
        simp [hne]
      rw [hCong, Nat.add_comm]
    · have hkLt : k.val < n := by
        have h1 := k.isLt
        have h2 : k.val ≠ n := fun hv => hk (Fin.ext hv)
        omega
      let k' : Fin n := ⟨k.val, hkLt⟩
      have hkEq : k'.castSucc = k := Fin.ext rfl
      have hneLast : Fin.last n ≠ k := fun h => hk h.symm
      simp only [qsum_succ, hneLast, ↓reduceIte]
      have ih := qsum_split_at n k' (fun i => f i.castSucc)
      rw [ih, hkEq]
      have hCong : qsum n (fun i => if i = k' then 0 else f i.castSucc) =
          qsum n (fun i => if i.castSucc = k then 0 else f i.castSucc) := by
        apply qsum_congr
        intro i
        have hiff : (i = k') ↔ (i.castSucc = k) := by
          constructor
          · intro h; subst h; exact hkEq
          · intro h
            have hv : i.val = k'.val := congrArg (fun x : Fin (n + 1) => x.val) h
            exact Fin.ext hv
        by_cases h : i = k'
        · have h2 := hiff.mp h
          rw [show (if i = k' then 0 else f i.castSucc) = 0 by simp [h],
              show (if i.castSucc = k then 0 else f i.castSucc) = 0 by simp [h2]]
        · have h2 := mt hiff.mpr h
          rw [show (if i = k' then 0 else f i.castSucc) = f i.castSucc by simp [h],
              show (if i.castSucc = k then 0 else f i.castSucc) = f i.castSucc by simp [h2]]
      rw [hCong]
      omega

/-- Exact finite-sum invariance under any bijection `σ : Fin n → Fin n` with explicit inverse `τ`
    (`∀ i, τ (σ i) = i` and `∀ j, σ (τ j) = j`). Zero classical axioms. -/
theorem qsum_bij_eq {n : Nat} (σ τ : Fin n → Fin n)
    (hL : ∀ i, τ (σ i) = i) (hR : ∀ j, σ (τ j) = j) (f : Fin n → Nat) :
    qsum n (fun i => f (σ i)) = qsum n f := by
  -- Induct on the count of non-zero support indices of `f` (`≤ n`) via strong induction on `k`
  -- tracking how many positions `i` have `i.val < m` zeroed out.
  have hAux : ∀ (m : Nat) (g : Fin n → Nat),
      (∀ i : Fin n, m ≤ i.val → g i = 0) →
      qsum n (fun i => g (σ i)) = qsum n g := by
    intro m
    induction m with
    | zero =>
      intro g hg
      have h1 : qsum n (fun i => g (σ i)) = 0 := by
        rw [show (0 : Nat) = qsum n (fun _ => 0) by simp]
        exact qsum_congr fun i => hg (σ i) (Nat.zero_le _)
      have h2 : qsum n g = 0 := by
        rw [show (0 : Nat) = qsum n (fun _ => 0) by simp]
        exact qsum_congr fun i => hg i (Nat.zero_le _)
      rw [h1, h2]
    | succ m ih =>
      intro g hg
      by_cases hmn : m < n
      · let k : Fin n := ⟨m, hmn⟩
        let g' : Fin n → Nat := fun i => if i = k then 0 else g i
        have hg' : ∀ i : Fin n, m ≤ i.val → g' i = 0 := by
          intro i hi
          by_cases hik : i = k
          · simp [g', hik]
          · have hgt : m + 1 ≤ i.val := by
              have hne : i.val ≠ m := fun hv => hik (Fin.ext hv)
              omega
            simp [g', hik, hg i hgt]
        have hRight := qsum_split_at n k g
        have hLeft := qsum_split_at n (τ k) (fun i => g (σ i))
        rw [hR k] at hLeft
        have hLeftCong : qsum n (fun i => if i = τ k then 0 else g (σ i)) =
            qsum n (fun i => g' (σ i)) := by
          apply qsum_congr
          intro i
          have hiff : (i = τ k) ↔ (σ i = k) := by
            constructor
            · intro h; rw [h, hR k]
            · intro h; rw [← hL i, h]
          by_cases h : i = τ k
          · have h2 := hiff.mp h
            rw [show (if i = τ k then 0 else g (σ i)) = 0 by simp [h],
                show g' (σ i) = 0 by simp [g', h2]]
          · have h2 := mt hiff.mpr h
            rw [show (if i = τ k then 0 else g (σ i)) = g (σ i) by simp [h],
                show g' (σ i) = g (σ i) by simp [g', h2]]
        rw [hLeftCong, ih g' hg'] at hLeft
        rw [hLeft, hRight]
      · exact ih g (fun i hi => hg i (by have := i.isLt; omega))
  exact hAux n f (fun i hi => absurd i.isLt (Nat.not_lt.mpr hi))

/-- `BitVec w` XOR involution on `Fin (2 ^ w)`: `x ↦ x ^^^ k` is a bijection on `Fin (2 ^ w)`. -/
def finXor (w : Nat) (k : BitVec w) (x : Fin (2 ^ w)) : Fin (2 ^ w) :=
  ⟨((BitVec.ofNat w x.val) ^^^ k).toNat, BitVec.isLt _⟩

theorem finXor_involutive (w : Nat) (k : BitVec w) (x : Fin (2 ^ w)) :
    finXor w k (finXor w k x) = x := by
  apply Fin.ext
  simp only [finXor]
  have h1 : BitVec.ofNat w ((BitVec.ofNat w x.val ^^^ k).toNat) = BitVec.ofNat w x.val ^^^ k := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [h1, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt x.isLt

/-- Pre-open adversary view of an active `(t, N)` `Cut-the-Hash` ceremony when the MAC check fails
    or a party aborts before `OpenPermit` is granted.
    - `advShare`: adversary's share of the secret (`< t` parties -> independent of honest share)
    - `maskedOut`: uniformly one-time-padded output `chainOut ^^^ r` (where `r = r_adv ^^^ r_honest`)
    - `blindedMacTag`: honest party's blinded MAC check tag `mac_h ^^^ (maskedOut * Δ_h) ^^^ z_h`
    - `aborted`: whether the ceremony aborted before releasing `r_honest` (`true` -> zero release). -/
structure PreOpenAbortView (w m : Nat) where
  advShare : BitVec w
  maskedOut : BitVec w
  blindedMacTag : BitVec m
  aborted : Bool
  deriving DecidableEq

/-- Ceremony outcome type: either aborted prior to opening, or released with chain starts. -/
inductive CeremonyOutcome (w : Nat) where
  | aborted
  | released (chainStarts : BitVec w)
  deriving DecidableEq

/-- Honest party's pre-open transcript generator under secret `sk`, public chain oracle `chainOut`,
    adversary-controlled coins `(advShare, rAdv, zAdv, deltaHonest, macHonestFn)`, and honest
    party's uniform coins `(rHonest, zHonest) ∈ Fin (2^w) × Fin (2^m)`.
    When `macCheckOk = false` (MAC check failed or abort triggered), `rHonest` is NEVER released! -/
def preOpenAbortExperiment (w m : Nat)
    (chainOut : BitVec w → BitVec w)
    (macTagFn : BitVec w → BitVec w → BitVec m)
    (advShare rAdv : BitVec w)
    (sk : BitVec w)
    (rHonest : Fin (2 ^ w)) (zHonest : Fin (2 ^ m)) : PreOpenAbortView w m :=
  let rH := BitVec.ofNat w rHonest.val
  let zH := BitVec.ofNat m zHonest.val
  let u := chainOut sk ^^^ rAdv ^^^ rH
  let wTag := macTagFn sk u ^^^ zH
  { advShare := advShare
    maskedOut := u
    blindedMacTag := wTag
    aborted := true }

/-- Exact count of uniform honest coin pairs `(rHonest, zHonest) ∈ Fin (2^w) × Fin (2^m)` on which
    distinguisher `D` outputs `true` in the pre-open abort experiment for secret `sk`. -/
def countAbortView (w m : Nat)
    (chainOut : BitVec w → BitVec w)
    (macTagFn : BitVec w → BitVec w → BitVec m)
    (advShare rAdv : BitVec w)
    (sk : BitVec w)
    (D : PreOpenAbortView w m → Bool) : Nat :=
  qsum2 (2 ^ w) (2 ^ m) fun rH zH =>
    if D (preOpenAbortExperiment w m chainOut macTagFn advShare rAdv sk rH zH) then 1 else 0

/-- **Theorem 1 (`cutTheHash_abort_zero_secret_leakage`)**:
    For ANY bit widths `w, m`, ANY chain evaluation oracle `chainOut`, ANY MAC tag function
    `macTagFn`, ANY two distinct secrets `sk₀, sk₁` (`(SK.seed, SK.prf)`), ANY adversary shares
    `(advShare, rAdv)`, and ANY distinguisher `D : PreOpenAbortView w m → Bool`:
    the adversary's view upon abort / MAC failure prior to chain-start release has **exact
    statistical distance `SD = 0`** (`natAbsDiff = 0`) between `sk₀` and `sk₁`! -/
theorem cutTheHash_abort_zero_secret_leakage (w m : Nat)
    (chainOut : BitVec w → BitVec w)
    (macTagFn : BitVec w → BitVec w → BitVec m)
    (advShare rAdv sk₀ sk₁ : BitVec w)
    (D : PreOpenAbortView w m → Bool) :
    natAbsDiff
      (countAbortView w m chainOut macTagFn advShare rAdv sk₀ D)
      (countAbortView w m chainOut macTagFn advShare rAdv sk₁ D) = 0 := by
  rw [natAbsDiff_eq_zero_iff]
  unfold countAbortView qsum2
  symm
  -- Shift `rH` by `Δr = chainOut sk₀ ^^^ chainOut sk₁` (exact bijection on `Fin (2^w)`!)
  let Δr : BitVec w := chainOut sk₀ ^^^ chainOut sk₁
  rw [← qsum_bij_eq (finXor w Δr) (finXor w Δr) (finXor_involutive w Δr) (finXor_involutive w Δr)]
  apply qsum_congr
  intro rH
  let u₀ : BitVec w := chainOut sk₀ ^^^ rAdv ^^^ BitVec.ofNat w rH.val
  have hUeq : chainOut sk₁ ^^^ rAdv ^^^ BitVec.ofNat w (finXor w Δr rH).val = u₀ := by
    simp only [finXor, BitVec.ofNat_toNat, BitVec.setWidth_eq, u₀, Δr]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor]
    cases (chainOut sk₀).getLsbD i <;> cases (chainOut sk₁).getLsbD i <;>
    cases rAdv.getLsbD i <;> cases (BitVec.ofNat w rH.val).getLsbD i <;> decide
  -- For fixed `rH` (hence fixed `u₀`), shift `zH` by `Δz = macTagFn sk₀ u₀ ^^^ macTagFn sk₁ u₀`!
  let Δz : BitVec m := macTagFn sk₀ u₀ ^^^ macTagFn sk₁ u₀
  rw [← qsum_bij_eq (finXor m Δz) (finXor m Δz) (finXor_involutive m Δz) (finXor_involutive m Δz)]
  apply qsum_congr
  intro zH
  have hZeq : macTagFn sk₁ u₀ ^^^ BitVec.ofNat m (finXor m Δz zH).val =
      macTagFn sk₀ u₀ ^^^ BitVec.ofNat m zH.val := by
    simp only [finXor, BitVec.ofNat_toNat, BitVec.setWidth_eq, Δz]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor]
    cases (macTagFn sk₀ u₀).getLsbD i <;> cases (macTagFn sk₁ u₀).getLsbD i <;>
    cases (BitVec.ofNat m zH.val).getLsbD i <;> decide
  have hView :
      preOpenAbortExperiment w m chainOut macTagFn advShare rAdv sk₁ (finXor w Δr rH) (finXor m Δz zH) =
      preOpenAbortExperiment w m chainOut macTagFn advShare rAdv sk₀ rH zH := by
    unfold preOpenAbortExperiment
    dsimp only
    rw [hUeq, hZeq]
  dsimp only
  rw [hView]

/-! ## 2. General-`(t, N)` `BeltLatch` Disjoint Leases under `2 * t > N + f` -/

/-- A leaf-window lease `[start, start + count)` with non-empty length `0 < count`. -/
structure LeafLease where
  leaseId : Nat
  start : Nat
  count : Nat
  deriving DecidableEq

/-- Membership of a leaf index `leaf` in lease `L`. -/
def inLease (L : LeafLease) (leaf : Nat) : Prop :=
  L.start ≤ leaf ∧ leaf < L.start + L.count

/-- Strict disjointness of two leaf intervals `I₁ ∩ I₂ = ∅`. -/
def disjointLeases (L₁ L₂ : LeafLease) : Prop :=
  ∀ leaf : Nat, ¬ (inLease L₁ leaf ∧ inLease L₂ leaf)

/-- Count of `Fin n` elements satisfying boolean predicate `p`. -/
def countPred (n : Nat) (p : Fin n → Bool) : Nat :=
  qsum n fun i => if p i then 1 else 0

theorem countPred_le (n : Nat) (p : Fin n → Bool) : countPred n p ≤ n := by
  unfold countPred
  have h := qsum_le_mul (n := n) (c := 1) (f := fun i => if p i then 1 else 0)
    (fun i => by split <;> omega)
  omega

/-- Inclusion-exclusion lower bound on the intersection of two boolean subsets of `Fin n`:
    `|S₁ ∩ S₂| + n ≥ |S₁| + |S₂|`. -/
theorem countPred_and_add_n_ge (n : Nat) (p q : Fin n → Bool) :
    countPred n p + countPred n q ≤ countPred n (fun i => p i && q i) + n := by
  unfold countPred
  have hLe : qsum n (fun i => (if p i then 1 else 0) + (if q i then 1 else 0)) ≤
      qsum n (fun i => (if p i && q i then 1 else 0) + 1) := by
    apply qsum_le_qsum
    intro i
    cases p i <;> cases q i <;> decide
  rw [qsum_add, qsum_add, qsum_const, Nat.mul_one] at hLe
  exact hLe

/-- If `|S| > |Bad|`, there exists a constructive witness `i : Fin n` with `S i = true` and
    `Bad i = false` (i.e., an honest witness!). -/
theorem exists_outside_bad {n : Nat} (S Bad : Fin n → Bool)
    (hGt : countPred n Bad < countPred n S) :
    ∃ i : Fin n, S i = true ∧ Bad i = false := by
  -- Use computable `findFin?` from `Dsig.Prelude.CountingGame` (zero classical axioms!).
  cases hFind : findFin? n (fun i => S i && !Bad i) with
  | some i =>
    have hHit := findFin?_some hFind
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hHit
    exact ⟨i, hHit.1, hHit.2⟩
  | none =>
    exfalso
    have hAll := findFin?_none hFind
    have hLe : countPred n S ≤ countPred n Bad := by
      unfold countPred
      apply qsum_le_qsum
      intro i
      have hi := hAll i
      cases hS : S i <;> cases hB : Bad i <;> simp_all
    omega

/-- **General-`(t, N)` Constructive Quorum Intersection Lemma**:
    For ANY `N, t, f` with `2 * t > N + f`, ANY honest predicate `honest : Fin N → Bool` with at
    most `f` Byzantine signers (`countPred N (fun i => !honest i) ≤ f`), and ANY two `t`-quorums
    `S₁, S₂` (`countPred N S₁ ≥ t`, `countPred N S₂ ≥ t`), there exists an **honest signer** in
    `S₁ ∩ S₂`! -/
theorem quorum_intersection_has_honest_witness {N t f : Nat}
    (hQuorum : N + f < 2 * t)
    (honest S₁ S₂ : Fin N → Bool)
    (hByz : countPred N (fun i => !honest i) ≤ f)
    (hS₁ : t ≤ countPred N S₁)
    (hS₂ : t ≤ countPred N S₂) :
    ∃ p : Fin N, S₁ p = true ∧ S₂ p = true ∧ honest p = true := by
  have hInter := countPred_and_add_n_ge N S₁ S₂
  have hGt : countPred N (fun i => !honest i) < countPred N (fun i => S₁ i && S₂ i) := by omega
  obtain ⟨p, hpIn, hpNotBad⟩ := exists_outside_bad (fun i => S₁ i && S₂ i) (fun i => !honest i) hGt
  simp only [Bool.and_eq_true] at hpIn
  have hpHon : honest p = true := by cases h : honest p <;> simp_all
  exact ⟨p, hpIn.1, hpIn.2, hpHon⟩

/-- A `BeltLatch` quorum certificate pairing a `LeafLease` with its endorsing signer subset `S`. -/
structure CertifiedLease (N : Nat) where
  lease : LeafLease
  signers : Fin N → Bool

/-- Honest monotone `BeltLatch` policy: any honest signer `p` that endorses two distinct leases
    `L₁ ≠ L₂` enforces strict disjointness of their leaf intervals (`I₁ ∩ I₂ = ∅`), because each
    honest signer advances its fsync'd `high_water_leaf` monotonically before signing the next lease. -/
def HonestMonotoneBeltLatch {N : Nat} (honest : Fin N → Bool) (signed : Fin N → LeafLease → Prop) : Prop :=
  ∀ p : Fin N, honest p = true →
    ∀ L₁ L₂ : LeafLease, signed p L₁ → signed p L₂ → L₁ ≠ L₂ → disjointLeases L₁ L₂

/-- **Theorem 2 (`beltLatch_disjoint_leases_under_byzantine_minority`)**:
    For general `(t, N)` with `2 * t > N + f` and at most `f` Byzantine signers, ANY two distinct
    quorum-certified leases `C₁, C₂` (`C₁.lease ≠ C₂.lease`) endorsed by `t`-quorums have
    **strictly disjoint leaf intervals `I₁ ∩ I₂ = ∅`**! -/
theorem beltLatch_disjoint_leases_under_byzantine_minority {N t f : Nat}
    (hQuorum : N + f < 2 * t)
    (honest : Fin N → Bool)
    (signed : Fin N → LeafLease → Prop)
    (hByz : countPred N (fun i => !honest i) ≤ f)
    (hHonest : HonestMonotoneBeltLatch honest signed)
    (C₁ C₂ : CertifiedLease N)
    (hQ₁ : t ≤ countPred N C₁.signers)
    (hQ₂ : t ≤ countPred N C₂.signers)
    (hValid₁ : ∀ p, C₁.signers p = true → signed p C₁.lease)
    (hValid₂ : ∀ p, C₂.signers p = true → signed p C₂.lease)
    (hNe : C₁.lease ≠ C₂.lease) :
    disjointLeases C₁.lease C₂.lease := by
  obtain ⟨p, hp₁, hp₂, hpHon⟩ :=
    quorum_intersection_has_honest_witness hQuorum honest C₁.signers C₂.signers hByz hQ₁ hQ₂
  exact hHonest p hpHon C₁.lease C₂.lease (hValid₁ p hp₁) (hValid₂ p hp₂) hNe

/-! ## 3. General-`(t, N)` Pure-Keccak `JortsKeccak` Threshold Identity -/

/-- Byte-wise XOR of two equal-length byte lists. -/
def xorBytes : List UInt8 → List UInt8 → List UInt8
  | a :: as, b :: bs => (a ^^^ b) :: xorBytes as bs
  | [], bs => bs
  | as, [] => as

/-- Reconstruct a secret byte list of length `len` from `t` Lagrange-weighted additive XOR shares. -/
def reconstructXor (len : Nat) (shares : List (List UInt8)) : List UInt8 :=
  shares.foldl xorBytes (List.replicate len 0)

/-- `GF(2^8)` multiplication modulo `0x11B` (matches `gf256_mul` in `cut_the_hash.rs`). -/
def gf256Mul (a b : UInt8) : UInt8 :=
  let rec loop (k : Nat) (aa bb acc : UInt8) : UInt8 :=
    match k with
    | 0 => acc
    | k' + 1 =>
      let acc' := if (bb &&& 1) == 1 then acc ^^^ aa else acc
      let aa' := if (aa &&& 0x80) != 0 then (aa <<< 1) ^^^ 0x1B else aa <<< 1
      loop k' aa' (bb >>> 1) acc'
  loop 8 a b 0

/-- Local Shamir-to-additive-XOR conversion on a byte list: multiply every byte by `λ_p` in `GF(2^8)`. -/
def scaleShareGf256 (lam : UInt8) (share : List UInt8) : List UInt8 :=
  share.map (gf256Mul lam)

/-- `GF(2^8)` distributivity over XOR (`λ * (a ⊕ b) = (λ * a) ⊕ (λ * b)`): ensures linear
    Lagrange combination over `GF(2^8)` yields exact `GF(2)` additive XOR shares bit-for-bit! -/
theorem gf256Mul_xor_distrib (lam a b : UInt8) :
    gf256Mul lam (a ^^^ b) = gf256Mul lam a ^^^ gf256Mul lam b := by
  -- Check by bit-decomposition over the 8 iterations of `gf256Mul.loop`:
  have hLoop : ∀ (k : Nat) (x y z acc1 acc2 : UInt8),
      gf256Mul.loop k x (y ^^^ z) (acc1 ^^^ acc2) =
        gf256Mul.loop k x y acc1 ^^^ gf256Mul.loop k x z acc2 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; rfl
    | succ k' ih =>
      intro x y z acc1 acc2
      unfold gf256Mul.loop
      have hShift : (y ^^^ z) >>> (1 : UInt8) = (y >>> (1 : UInt8)) ^^^ (z >>> (1 : UInt8)) := by
        apply UInt8.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        simp only [UInt8.toBitVec_shiftRight, UInt8.toBitVec_xor, BitVec.ushiftRight_eq',
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
      have hBit : ∀ u : UInt8, (u &&& 1 == 1) = u.toBitVec.getLsbD 0 := by
        intro u
        revert u
        decide
      have hXor4 : ∀ a b c : UInt8, a ^^^ b ^^^ c = (a ^^^ c) ^^^ b ∧ a ^^^ b ^^^ c = a ^^^ (b ^^^ c) := by
        intro a b c
        constructor <;> (
          apply UInt8.eq_of_toBitVec_eq
          apply BitVec.eq_of_getLsbD_eq
          intro i _
          simp only [UInt8.toBitVec_xor, BitVec.getLsbD_xor]
          cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> decide)
      have hXorCancel : ∀ a b c : UInt8, a ^^^ b = (a ^^^ c) ^^^ (b ^^^ c) := by
        intro a b c
        apply UInt8.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        simp only [UInt8.toBitVec_xor, BitVec.getLsbD_xor]
        cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> decide
      have hAcc :
          (if ((y ^^^ z) &&& 1) == 1 then acc1 ^^^ acc2 ^^^ x else acc1 ^^^ acc2) =
          (if (y &&& 1) == 1 then acc1 ^^^ x else acc1) ^^^
          (if (z &&& 1) == 1 then acc2 ^^^ x else acc2) := by
        have hB : ((y ^^^ z) &&& 1 == 1) = ((y &&& 1 == 1) ^^ (z &&& 1 == 1)) := by
          rw [hBit, hBit, hBit, UInt8.toBitVec_xor, BitVec.getLsbD_xor]
        rw [hB]
        cases hy : (y &&& 1 == 1) <;> cases hz : (z &&& 1 == 1) <;>
          simp only [Bool.xor_false, Bool.xor_true, ↓reduceIte]
        · rfl
        · exact (hXor4 acc1 acc2 x).2
        · exact (hXor4 acc1 acc2 x).1
        · exact hXorCancel acc1 acc2 x
      rw [hShift, hAcc]
      exact ih _ _ _ _ _
  have h0 := hLoop 8 lam a b 0 0
  simpa [gf256Mul] using h0

/-- Pure-Keccak (`TurboSHAKE256`, domain `0x31`) tweakable hash `H_n(tag ‖ pkSeed ‖ payload)`. -/
def cthHash (n : Nat) (tag : List UInt8) (pkSeed payload : List UInt8) : List UInt8 :=
  turboShake256List (tag ++ pkSeed ++ payload) 0x31 n

/-- Single WOTS+C chain evaluation `F^steps(startNode)` starting at `startStep`. -/
def jortsChainSteps (n : Nat) (pkSeed : List UInt8) (leaf chain : UInt8) :
    Nat → Nat → List UInt8 → List UInt8
  | _, 0, node => node
  | step, rem + 1, node =>
    let next := cthHash n [0x01, leaf, chain, UInt8.ofNat step] pkSeed node
    jortsChainSteps n pkSeed leaf chain (step + 1) rem next

/-- Standard `JortsKeccak` signature structure. -/
structure JortsSig where
  leaf : UInt8
  ctr : Nat
  salt : List UInt8
  chains : List (List UInt8)
  authPath : List (List UInt8)
  deriving DecidableEq

/-- Public deterministic WOTS+C digit schedule `(ctr, digits)` derived solely from `(pkSeed, pkRoot, leaf, salt, msg)`. -/
abbrev GrindOracle := List UInt8 → List UInt8 → UInt8 → List UInt8 → List UInt8 → Nat × List Nat

/-- Single-signer reference `JortsKeccak` signing (`jortsSignSingle`). -/
def jortsSignSingle (n : Nat) (grind : GrindOracle)
    (skSeed skPrf pkSeed pkRoot : List UInt8) (authPath : List (List UInt8))
    (leaf : UInt8) (msg : List UInt8) : JortsSig :=
  let salt := cthHash n [0x07, leaf] pkSeed (skPrf ++ msg)
  let (ctr, digits) := grind pkSeed pkRoot leaf salt msg
  let chains := digits.zipIdx.map fun (d, c) =>
    let skC := cthHash n [0x00, leaf, UInt8.ofNat c] pkSeed skSeed
    jortsChainSteps n pkSeed leaf (UInt8.ofNat c) 0 d skC
  { leaf := leaf, ctr := ctr, salt := salt, chains := chains, authPath := authPath }

/-- General-`(t, N)` active-MPC `Cut-the-Hash` oracle state:
    evaluates a boolean function `f : List UInt8 → List UInt8` over `t`-party additive XOR shares
    of a `len`-byte secret, subject to pre-open `GF(2^128)` MAC verification (`macTotal = 0#128`).
    Returns `none` (`CeremonyOutcome.aborted`) if `macTotal ≠ 0#128`. -/
def mpcCutEval (len : Nat) (f : List UInt8 → List UInt8)
    (additiveShares : List (List UInt8)) (macShares : List (BitVec 128)) : Option (List UInt8) :=
  let macTotal := macShares.foldl (· ^^^ ·) 0#128
  if macTotal == 0#128 then
    some (f (reconstructXor len additiveShares))
  else
    none

/-- General-`(t, N)` `Cut-the-Hash` threshold `JortsKeccak` signing:
    1. Evaluates `salt = PRF_msg(SK.prf, ...)` inside active `(t, N)` MPC behind MAC barrier `macPrf`.
    2. Runs public `grind` (`0` MPC gates!) on `(pkSeed, pkRoot, leaf, salt, msg)` -> `(ctr, digits)`.
    3. Evaluates each WOTS+C chain prefix `F^{d_c}(PRF(SK.seed, c))` inside active `(t, N)` MPC
       behind MAC barrier `macChains` (opening ONLY `F^{d_c}(sk_c)`).
    4. Attaches the public Merkle `authPath`. -/
def jortsSignThreshold (n : Nat) (grind : GrindOracle)
    (seedLen prfLen : Nat)
    (skSeedShares skPrfShares : List (List UInt8))
    (macPrf macChains : List (BitVec 128))
    (pkSeed pkRoot : List UInt8) (authPath : List (List UInt8))
    (leaf : UInt8) (msg : List UInt8) : Option JortsSig := do
  let salt ← mpcCutEval prfLen (fun prf => cthHash n [0x07, leaf] pkSeed (prf ++ msg))
    skPrfShares macPrf
  let (ctr, digits) := grind pkSeed pkRoot leaf salt msg
  let chains ← digits.zipIdx.mapM fun (d, c) =>
    mpcCutEval seedLen
      (fun seed =>
        let skC := cthHash n [0x00, leaf, UInt8.ofNat c] pkSeed seed
        jortsChainSteps n pkSeed leaf (UInt8.ofNat c) 0 d skC)
      skSeedShares macChains
  pure { leaf := leaf, ctr := ctr, salt := salt, chains := chains, authPath := authPath }

private theorem mapM_some_eq {α β : Type} (f : α → β) :
    ∀ xs : List α, xs.mapM (fun x => some (f x)) = some (xs.map f)
  | [] => rfl
  | x :: xs => by
    simp only [List.mapM_cons, List.map_cons, mapM_some_eq f xs]
    rfl

/-- **Theorem 3 (`cutTheHash_jorts_signature_identical`)**:
    For ANY `(t, N)` active-quorum shares `(skSeedShares, skPrfShares)` whose XOR reconstructions
    equal `(skSeed, skPrf)` and whose pre-open `GF(2^128)` MAC checks verify (`macTotal = 0#128`),
    the threshold `Cut-the-Hash` signature equals single-signer `jortsSignSingle` **byte-for-byte**! -/
theorem cutTheHash_jorts_signature_identical (n : Nat) (grind : GrindOracle)
    (seedLen prfLen : Nat)
    (skSeedShares skPrfShares : List (List UInt8))
    (macPrf macChains : List (BitVec 128))
    (pkSeed pkRoot : List UInt8) (authPath : List (List UInt8))
    (leaf : UInt8) (msg : List UInt8)
    (hMacPrf : macPrf.foldl (· ^^^ ·) 0#128 = 0#128)
    (hMacChains : macChains.foldl (· ^^^ ·) 0#128 = 0#128) :
    jortsSignThreshold n grind seedLen prfLen skSeedShares skPrfShares macPrf macChains
      pkSeed pkRoot authPath leaf msg =
    some (jortsSignSingle n grind
      (reconstructXor seedLen skSeedShares)
      (reconstructXor prfLen skPrfShares)
      pkSeed pkRoot authPath leaf msg) := by
  unfold jortsSignThreshold jortsSignSingle mpcCutEval
  simp only [hMacPrf, hMacChains, beq_self_eq_true, ↓reduceIte]
  change Option.bind (some _) _ = _
  simp only [Option.bind_some]
  rw [mapM_some_eq]
  rfl

/-! ## 4. Negative Teeth (Non-Vacuous Falsifiers) -/

/-- **Negative Tooth 1 (`tooth_beltLatch_split_brain_when_2t_le_N_plus_f`)**:
    Whenever `2 * t ≤ N + f` (with `1 ≤ t ≤ N` and `f < t` or `f ≤ N`), quorum intersection fails:
    there exists an honest/Byzantine partition with at most `f` Byzantines and TWO distinct
    `t`-quorums `S₁, S₂` whose intersection is 100% Byzantine — enabling TWO **overlapping**
    certified leases (`[0, 1)` and `[0, 1)` with distinct IDs `1 ≠ 2`) while EVERY honest signer
    strictly obeys `HonestMonotoneBeltLatch`! -/
theorem tooth_beltLatch_split_brain_when_2t_le_N_plus_f (N t f : Nat)
    (hTpos : 1 ≤ t) (hTle : t ≤ N) (hFle : f ≤ t) (hNoInter : 2 * t ≤ N + f) :
    ∃ (honest : Fin N → Bool) (signed : Fin N → LeafLease → Prop)
      (C₁ C₂ : CertifiedLease N),
      countPred N (fun i => !honest i) ≤ f ∧
      HonestMonotoneBeltLatch honest signed ∧
      t ≤ countPred N C₁.signers ∧
      t ≤ countPred N C₂.signers ∧
      (∀ p, C₁.signers p = true → signed p C₁.lease) ∧
      (∀ p, C₂.signers p = true → signed p C₂.lease) ∧
      C₁.lease ≠ C₂.lease ∧
      ¬ disjointLeases C₁.lease C₂.lease := by
  -- Partition `Fin N`:
  --   `[0, f)`: Byzantine signers (exactly `f` of them — wait: `f ≤ t ≤ N`)
  --   `[f, t)`: honest signers endorsing ONLY `L₁` (`t - f` of them)
  --   `[t, 2*t - f)`: honest signers endorsing ONLY `L₂` (`t - f` of them, valid since `2*t - f ≤ N`!)
  --   `[2*t - f, N)`: idle honest signers.
  let L₁ : LeafLease := ⟨1, 0, 1⟩
  let L₂ : LeafLease := ⟨2, 0, 1⟩
  let honest : Fin N → Bool := fun i => decide (f ≤ i.val)
  let S₁ : Fin N → Bool := fun i => decide (i.val < t)
  let S₂ : Fin N → Bool := fun i => decide (i.val < f ∨ (t ≤ i.val ∧ i.val < 2 * t - f))
  let signed : Fin N → LeafLease → Prop := fun p L =>
    (S₁ p = true ∧ L = L₁) ∨ (S₂ p = true ∧ L = L₂)
  have hCountLt : ∀ (m : Nat) (k : Nat), k ≤ m → countPred m (fun i => decide (i.val < k)) = k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
    | succ m ih =>
      intro k hk
      unfold countPred
      rw [qsum_succ]
      dsimp only
      by_cases hkm : k ≤ m
      · have hFalse : decide ((Fin.last m).val < k) = false := decide_eq_false (by simp [Fin.last]; omega)
        simp only [hFalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih k hkm
      · have hkEq : k = m + 1 := by omega
        subst hkEq
        have hTrue : decide ((Fin.last m).val < m + 1) = true := decide_eq_true (by simp [Fin.last])
        simp only [hTrue, ↓reduceIte]
        have hAll : qsum m (fun i : Fin m => if decide (i.castSucc.val < m + 1) then 1 else 0) = m := by
          have : (fun i : Fin m => if decide (i.castSucc.val < m + 1) then 1 else 0) = fun _ => 1 := by
            funext i; have := i.isLt; simp [Fin.castSucc, show i.val < m + 1 by omega]
          rw [this, qsum_const, Nat.mul_one]
        rw [hAll]
  have hCountRange : ∀ (m a b : Nat), a ≤ b → b ≤ m →
      countPred m (fun i => decide (a ≤ i.val ∧ i.val < b)) = b - a := by
    intro m
    induction m with
    | zero =>
      intro a b _ hb
      have h0 : a = 0 ∧ b = 0 := by omega
      rw [h0.1, h0.2]
      rfl
    | succ m ih =>
      intro a b hab hbm
      unfold countPred
      rw [qsum_succ]
      dsimp only
      by_cases hbm' : b ≤ m
      · have hF : decide (a ≤ (Fin.last m).val ∧ (Fin.last m).val < b) = false :=
          decide_eq_false (by simp [Fin.last]; omega)
        simp only [hF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih a b hab hbm'
      · have hbEq : b = m + 1 := by omega
        subst hbEq
        by_cases ham : a ≤ m
        · have hT : decide (a ≤ (Fin.last m).val ∧ (Fin.last m).val < m + 1) = true :=
            decide_eq_true (by simp [Fin.last]; omega)
          simp only [hT, ↓reduceIte]
          have hSub : qsum m (fun i : Fin m => if decide (a ≤ i.castSucc.val ∧ i.castSucc.val < m + 1) then 1 else 0) =
              countPred m (fun i => decide (a ≤ i.val ∧ i.val < m)) := by
            unfold countPred
            apply qsum_congr; intro i; have := i.isLt
            simp [Fin.castSucc, show i.val < m + 1 by omega]
          rw [hSub, ih a m ham (Nat.le_refl _)]; omega
        · have haEq : a = m + 1 := by omega
          subst haEq
          have hF : decide (m + 1 ≤ (Fin.last m).val ∧ (Fin.last m).val < m + 1) = false :=
            decide_eq_false (by simp [Fin.last])
          simp only [hF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have hZ : qsum m (fun i : Fin m => if decide (m + 1 ≤ i.castSucc.val ∧ i.castSucc.val < m + 1) then 1 else 0) = 0 := by
            rw [show (0 : Nat) = qsum m (fun _ => 0) by simp]
            apply qsum_congr; intro i; have := i.isLt
            simp [Fin.castSucc, show ¬ (m + 1 ≤ i.val) by omega]
          rw [hZ]; omega
  refine ⟨honest, signed, ⟨L₁, S₁⟩, ⟨L₂, S₂⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `countPred N (!honest) = f ≤ f`
    have hEq : countPred N (fun i => !honest i) = countPred N (fun i => decide (i.val < f)) := by
      unfold countPred; apply qsum_congr; intro i
      by_cases h : i.val < f
      · simp [honest, h, show ¬ (f ≤ i.val) by omega]
      · simp [honest, h, show f ≤ i.val by omega]
    rw [hEq, hCountLt N f (by omega)]
    exact Nat.le_refl f
  · -- Every honest signer signs AT MOST ONE lease, so `HonestMonotoneBeltLatch` holds vacuously cleanly!
    intro p hp L₁' L₂' hs1 hs2 hne
    have hGe : f ≤ p.val := of_decide_eq_true hp
    have hNotBoth : ¬ (S₁ p = true ∧ S₂ p = true) := by
      rintro ⟨h1, h2⟩
      have h1' : p.val < t := of_decide_eq_true h1
      have h2' : p.val < f ∨ (t ≤ p.val ∧ p.val < 2 * t - f) := of_decide_eq_true h2
      omega
    rcases hs1 with ⟨hs1, rfl⟩ | ⟨hs1, rfl⟩ <;> rcases hs2 with ⟨hs2, rfl⟩ | ⟨hs2, rfl⟩
    · exact absurd rfl hne
    · exact absurd ⟨hs1, hs2⟩ hNotBoth
    · exact absurd ⟨hs2, hs1⟩ hNotBoth
    · exact absurd rfl hne
  · -- `|S₁| = t`
    rw [hCountLt N t hTle]
    exact Nat.le_refl t
  · -- `|S₂| = f + (t - f) = t`
    have hSum : countPred N S₂ =
        countPred N (fun i => decide (i.val < f)) +
        countPred N (fun i => decide (t ≤ i.val ∧ i.val < 2 * t - f)) := by
      unfold countPred
      rw [← qsum_add]
      apply qsum_congr
      intro i
      by_cases h1 : i.val < f
      · have h2 : ¬ (t ≤ i.val ∧ i.val < 2 * t - f) := by omega
        simp [S₂, h1, h2]
      · by_cases h2 : t ≤ i.val ∧ i.val < 2 * t - f
        · simp [S₂, h1, h2]
        · simp [S₂, h1, h2]
    rw [hSum, hCountLt N f (by omega), hCountRange N t (2 * t - f) (by omega) (by omega)]
    omega
  · intro p hp; exact Or.inl ⟨hp, rfl⟩
  · intro p hp; exact Or.inr ⟨hp, rfl⟩
  · dsimp only [L₁, L₂]; intro h; cases h
  · -- Both `L₁` and `L₂` contain leaf `0`!
    intro hDisj
    exact hDisj 0 ⟨⟨Nat.le_refl 0, by dsimp only [L₁]; omega⟩, ⟨Nat.le_refl 0, by dsimp only [L₂]; omega⟩⟩

/-- **Negative Tooth 2 (`tooth_malformed_mac_share_triggers_abort`)**:
    Perturbing ANY party's `GF(2^128)` MAC share by ANY non-zero error `δ ≠ 0#128` flips the
    combined MAC check from `0#128` to `δ ≠ 0#128`, forcing `mpcCutEval` (and hence
    `jortsSignThreshold`) to abort with `none` before releasing any chain start! -/
theorem tooth_malformed_mac_share_triggers_abort (len : Nat) (f : List UInt8 → List UInt8)
    (additiveShares : List (List UInt8))
    (prefixMacs suffixMacs : List (BitVec 128))
    (honestTag δ : BitVec 128)
    (hHonestZero : (prefixMacs ++ honestTag :: suffixMacs).foldl (· ^^^ ·) 0#128 = 0#128)
    (hDeltaNe : δ ≠ 0#128) :
    mpcCutEval len f additiveShares (prefixMacs ++ (honestTag ^^^ δ) :: suffixMacs) = none := by
  have hFoldXor : ∀ (xs : List (BitVec 128)) (init : BitVec 128),
      xs.foldl (· ^^^ ·) init = init ^^^ xs.foldl (· ^^^ ·) 0#128 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, BitVec.zero_xor]
      rw [ih (init ^^^ x), ih x, BitVec.xor_assoc]
  have hTotal :
      (prefixMacs ++ (honestTag ^^^ δ) :: suffixMacs).foldl (· ^^^ ·) 0#128 = δ := by
    rw [List.foldl_append, List.foldl_cons, hFoldXor suffixMacs] at hHonestZero ⊢
    let P := prefixMacs.foldl (· ^^^ ·) 0#128
    let S := suffixMacs.foldl (· ^^^ ·) 0#128
    have hEq : (P ^^^ (honestTag ^^^ δ)) ^^^ S = ((P ^^^ honestTag) ^^^ S) ^^^ δ := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_xor]
      cases P.getLsbD i <;> cases honestTag.getLsbD i <;> cases δ.getLsbD i <;> cases S.getLsbD i <;> decide
    change (P ^^^ (honestTag ^^^ δ)) ^^^ S = δ
    change (P ^^^ honestTag) ^^^ S = 0#128 at hHonestZero
    rw [hEq, hHonestZero, BitVec.zero_xor]
  unfold mpcCutEval
  dsimp only
  rw [hTotal, beq_eq_false_iff_ne.mpr hDeltaNe]
  rfl

/-- **Negative Tooth 3 (`tooth_unblinded_early_open_leaks_secret`)**:
    If a broken implementation opens `chainOut sk` directly prior to MAC check (dropping the
    one-time-pad blinding `r`), then for ANY two secrets `sk₀, sk₁` with `chainOut sk₀ ≠ chainOut sk₁`
    there exists a distinguisher `D` achieving maximal distinguishing gap `= 2^w` (100% leakage),
    in stark contrast to `SD = 0` in `cutTheHash_abort_zero_secret_leakage`! -/
theorem tooth_unblinded_early_open_leaks_secret (w : Nat)
    (chainOut : BitVec w → BitVec w) (sk₀ sk₁ : BitVec w)
    (hNe : chainOut sk₀ ≠ chainOut sk₁) :
    ∃ D : BitVec w → Bool,
      natAbsDiff
        (qsum (2 ^ w) fun _ => if D (chainOut sk₀) then 1 else 0)
        (qsum (2 ^ w) fun _ => if D (chainOut sk₁) then 1 else 0) = 2 ^ w := by
  refine ⟨fun out => out == chainOut sk₀, ?_⟩
  simp only [beq_self_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hNe.symm, Bool.false_eq_true,
    qsum_const, Nat.mul_one, Nat.mul_zero, natAbsDiff, Nat.sub_zero, Nat.zero_sub, Nat.add_zero]

/-! ## 5. 256-Leaf Sliding Anti-Replay Window (`MAX_EPOCH_JUMP = 256`) -/

/-- Maximum forward leaf jump permitted in a single transition (`MAX_EPOCH_JUMP = 256`). -/
def maxEpochJump : Nat := 256

/-- Compact 256-leaf sliding anti-replay window mirroring `(base_leaf: u32, spent_bitmap: [u64; 4])`. -/
structure SlidingWindow where
  baseLeaf : Nat
  spentBits : BitVec 256
  deriving DecidableEq

/-- Fresh genesis sliding anti-replay window at leaf `0`. -/
def SlidingWindow.empty : SlidingWindow :=
  { baseLeaf := 0, spentBits := 0#256 }

/-- Whether `leaf` is already spent (either strictly below `baseLeaf` or marked in `spentBits`). -/
def SlidingWindow.isSpent (w : SlidingWindow) (leaf : Nat) : Bool :=
  decide (leaf < w.baseLeaf) ||
    (decide (leaf - w.baseLeaf < 256) && w.spentBits.getLsbD (leaf - w.baseLeaf))

/-- Highest set bit index `< k` inside `bits : BitVec 256`, or `none` if all bits `< k` are `0`. -/
def highestBitBelow (bits : BitVec 256) : Nat → Option Nat
  | 0 => none
  | k + 1 => if bits.getLsbD k then some k else highestBitBelow bits k

/-- Frontier leaf: smallest leaf strictly above all spent leaves (`baseLeaf` if window is empty). -/
def SlidingWindow.frontier (w : SlidingWindow) : Nat :=
  match highestBitBelow w.spentBits 256 with
  | some hi => w.baseLeaf + hi + 1
  | none => w.baseLeaf

/-- Count contiguous trailing `1`-bits starting from `idx` (bounded by `fuel`), for compaction. -/
def trailingOnesFrom (bits : BitVec 256) (idx : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if bits.getLsbD idx then 1 + trailingOnesFrom bits (idx + 1) fuel else 0

/-- Compact contiguous spent prefix starting at `baseLeaf`. -/
def SlidingWindow.compact (w : SlidingWindow) : SlidingWindow :=
  let k := trailingOnesFrom w.spentBits 0 256
  { baseLeaf := w.baseLeaf + k, spentBits := w.spentBits >>> k }

private theorem trailingOnesFrom_le (bits : BitVec 256) :
    ∀ (idx fuel : Nat), trailingOnesFrom bits idx fuel ≤ fuel
  | _, 0 => Nat.le_refl 0
  | idx, fuel + 1 => by
    unfold trailingOnesFrom
    split
    · have := trailingOnesFrom_le bits (idx + 1) fuel; omega
    · omega

private theorem trailingOnesFrom_true (bits : BitVec 256) :
    ∀ (idx fuel j : Nat), j < trailingOnesFrom bits idx fuel → bits.getLsbD (idx + j) = true
  | _, 0, _, hj => by simp [trailingOnesFrom] at hj
  | idx, fuel + 1, j, hj => by
    unfold trailingOnesFrom at hj
    split at hj
    · rename_i hBit
      cases j with
      | zero => simpa using hBit
      | succ j' =>
        have hSub := trailingOnesFrom_true bits (idx + 1) fuel j' (by omega)
        rwa [show idx + 1 + j' = idx + (j' + 1) by omega] at hSub
    · omega

private theorem getLsbD_one_shl (k i : Nat) (hk : k < 256) :
    (1#256 <<< k).getLsbD i = decide (i = k) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hik : i = k
  · subst hik
    have hlt : i < 256 := hk
    have hge : ¬ (i < i) := Nat.lt_irrefl i
    simp [hlt, hge]
  · by_cases hlt : i < 256
    · by_cases hlk : i < k
      · simp [hlt, hlk, hik]
      · have hpos : i - k ≠ 0 := by omega
        have hOne : (1#256).getLsbD (i - k) = false := by
          rw [BitVec.getLsbD_ofNat]
          have hnz : 0 < i - k := by omega
          have htb : Nat.testBit 1 (i - k) = false := by
            cases hsub : i - k with
            | zero => omega
            | succ d => simp [Nat.testBit_succ]
          simp [htb]
        simp [hlt, hlk, hik, hOne]
    · have hne : i ≠ k := by omega
      simp [hlt, hne]

private theorem frontier_ge_base (w : SlidingWindow) : w.baseLeaf ≤ w.frontier := by
  unfold SlidingWindow.frontier
  cases h : highestBitBelow w.spentBits 256 with
  | none => simp
  | some hi => simp; omega

/-- Exact invariance of `isSpent` under `SlidingWindow.compact`. -/
theorem isSpent_compact (w : SlidingWindow) (x : Nat) :
    w.compact.isSpent x = w.isSpent x := by
  unfold SlidingWindow.compact SlidingWindow.isSpent
  dsimp only
  let k := trailingOnesFrom w.spentBits 0 256
  change (decide (x < w.baseLeaf + k) ||
      (decide (x - (w.baseLeaf + k) < 256) && (w.spentBits >>> k).getLsbD (x - (w.baseLeaf + k)))) =
    (decide (x < w.baseLeaf) || (decide (x - w.baseLeaf < 256) && w.spentBits.getLsbD (x - w.baseLeaf)))
  have hkLe : k ≤ 256 := trailingOnesFrom_le w.spentBits 0 256
  by_cases hx1 : x < w.baseLeaf
  · have hx2 : x < w.baseLeaf + k := by omega
    simp [hx1, hx2]
  · by_cases hx2 : x < w.baseLeaf + k
    · have hDiff : x - w.baseLeaf < k := by omega
      have hDiff256 : x - w.baseLeaf < 256 := by omega
      have hBit : w.spentBits.getLsbD (x - w.baseLeaf) = true := by
        simpa using trailingOnesFrom_true w.spentBits 0 256 (x - w.baseLeaf) hDiff
      simp [hx1, hx2, hDiff256, hBit]
    · by_cases hx3 : x < w.baseLeaf + 256
      · have hDiff1 : x - (w.baseLeaf + k) < 256 := by omega
        have hDiff2 : x - w.baseLeaf < 256 := by omega
        have hAdd : k + (x - (w.baseLeaf + k)) = x - w.baseLeaf := by omega
        simp only [hx1, hx2, hDiff1, hDiff2, decide_false, decide_true, Bool.false_or, Bool.true_and,
          BitVec.getLsbD_ushiftRight, hAdd]
      · have hDiff2 : ¬ (x - w.baseLeaf < 256) := by omega
        simp only [hx1, hx2, hDiff2, decide_false, Bool.false_or, Bool.false_and]
        by_cases hDiff1 : x - (w.baseLeaf + k) < 256
        · have hGe : 256 ≤ k + (x - (w.baseLeaf + k)) := by omega
          simp only [hDiff1, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
          show w.spentBits.toNat.testBit (k + (x - (w.baseLeaf + k))) = false
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.spentBits.isLt (Nat.pow_le_pow_right (by decide) hGe))
        · simp [hDiff1]

/-- Transition rule of the 256-leaf sliding anti-replay window capped by `maxEpochJump = 256`. -/
def SlidingWindow.acceptLeaf (w : SlidingWindow) (maxLeaves leaf : Nat) : Option SlidingWindow :=
  if maxLeaves ≤ leaf then none
  else if leaf < w.baseLeaf then none
  else if w.frontier + maxEpochJump ≤ leaf then none
  else
    let off := leaf - w.baseLeaf
    if off < 256 then
      if w.spentBits.getLsbD off then none
      else some (SlidingWindow.compact { baseLeaf := w.baseLeaf, spentBits := w.spentBits ||| (1#256 <<< off) })
    else
      let shift := off - 255
      some (SlidingWindow.compact
        { baseLeaf := w.baseLeaf + shift, spentBits := (w.spentBits >>> shift) ||| (1#256 <<< 255) })

/-- **Theorem 4 (`slidingWindow_isSpent_monotone`)**:
    Every accepted leaf becomes permanently spent, and NO previously spent leaf is ever unmarked. -/
theorem slidingWindow_isSpent_monotone (w w' : SlidingWindow) (maxLeaves leaf : Nat)
    (hAcc : w.acceptLeaf maxLeaves leaf = some w') :
    w'.isSpent leaf = true ∧ ∀ x : Nat, w.isSpent x = true → w'.isSpent x = true := by
  unfold SlidingWindow.acceptLeaf at hAcc
  split at hAcc; · cases hAcc
  split at hAcc; · cases hAcc
  split at hAcc; · cases hAcc
  rename_i hCap hGeBase hJump
  dsimp only at hAcc
  split at hAcc
  · rename_i hOff
    split at hAcc; · cases hAcc
    cases hAcc
    constructor
    · rw [isSpent_compact]
      unfold SlidingWindow.isSpent
      simp only [hGeBase, hOff, decide_false, decide_true, Bool.false_or, Bool.true_and,
        BitVec.getLsbD_or, getLsbD_one_shl (leaf - w.baseLeaf) (leaf - w.baseLeaf) hOff,
        decide_true, Bool.or_true]
    · intro x hx
      rw [isSpent_compact]
      unfold SlidingWindow.isSpent at hx ⊢
      by_cases hlt : x < w.baseLeaf
      · simp [hlt]
      · simp only [hlt, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
        refine ⟨hx.1, ?_⟩
        rw [BitVec.getLsbD_or, hx.2, Bool.true_or]
  · rename_i hOffGe
    cases hAcc
    let shift := leaf - w.baseLeaf - 255
    constructor
    · change (SlidingWindow.compact
        { baseLeaf := w.baseLeaf + shift, spentBits := (w.spentBits >>> shift) ||| (1#256 <<< 255) }).isSpent leaf = true
      rw [isSpent_compact]
      unfold SlidingWindow.isSpent
      have hNotLt : ¬ (leaf < w.baseLeaf + shift) := by omega
      have hSub255 : leaf - (w.baseLeaf + shift) = 255 := by omega
      simp only [hNotLt, hSub255, decide_false, Bool.false_or, show 255 < 256 by decide,
        decide_true, Bool.true_and, BitVec.getLsbD_or, getLsbD_one_shl 255 255 (by decide),
        decide_true, Bool.or_true]
    · intro x hx
      change (SlidingWindow.compact
        { baseLeaf := w.baseLeaf + shift, spentBits := (w.spentBits >>> shift) ||| (1#256 <<< 255) }).isSpent x = true
      rw [isSpent_compact]
      unfold SlidingWindow.isSpent at hx ⊢
      by_cases hlt : x < w.baseLeaf + shift
      · simp [hlt]
      · have hxGeBase : ¬ (x < w.baseLeaf) := by omega
        simp only [hxGeBase, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hx
        have hSubLt : x - (w.baseLeaf + shift) < 256 := by omega
        have hAdd : shift + (x - (w.baseLeaf + shift)) = x - w.baseLeaf := by omega
        simp only [hlt, hSubLt, decide_false, decide_true, Bool.false_or, Bool.true_and,
          BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, hAdd, hx.2, Bool.true_or]

/-- Any leaf already marked spent is unconditionally rejected by `acceptLeaf`. -/
theorem slidingWindow_rejects_spent (w : SlidingWindow) (maxLeaves leaf : Nat)
    (hSpent : w.isSpent leaf = true) :
    w.acceptLeaf maxLeaves leaf = none := by
  unfold SlidingWindow.isSpent at hSpent
  unfold SlidingWindow.acceptLeaf
  split; · rfl
  split; · rfl
  split; · rfl
  rename_i _ hGeBase _
  simp only [hGeBase, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hSpent
  dsimp only
  simp [hSpent.1, hSpent.2]

/-- **Theorem 5 (`slidingWindow_no_double_spend`)**:
    Accepting `leaf` transitions to a window where `leaf` can NEVER be accepted again. -/
theorem slidingWindow_no_double_spend (w w' : SlidingWindow) (maxLeaves leaf : Nat)
    (hAcc : w.acceptLeaf maxLeaves leaf = some w') :
    w'.acceptLeaf maxLeaves leaf = none :=
  slidingWindow_rejects_spent w' maxLeaves leaf (slidingWindow_isSpent_monotone w w' maxLeaves leaf hAcc).1

/-- **Theorem 6 (`slidingWindow_out_of_order_no_burn`)**:
    When two unspent leaves `a < b` lie inside the same 256-leaf window `[baseLeaf, baseLeaf + 256)`,
    settling the higher leaf `b` FIRST does NOT burn `a`: `a` remains unspent and subsequently
    succeeds cleanly (`0` burned leaves under out-of-order Solana tx landing!). -/
theorem slidingWindow_out_of_order_no_burn (w : SlidingWindow) (maxLeaves a b : Nat)
    (hBaseA : w.baseLeaf ≤ a) (hLt : a < b) (hWinB : b < w.baseLeaf + 256) (hCapB : b < maxLeaves)
    (hUnspentA : w.isSpent a = false) (hUnspentB : w.isSpent b = false) :
    ∃ w₁ w₂ : SlidingWindow,
      w.acceptLeaf maxLeaves b = some w₁ ∧
      w₁.isSpent a = false ∧
      w₁.acceptLeaf maxLeaves a = some w₂ := by
  have hFront := frontier_ge_base w
  have hBbit : w.spentBits.getLsbD (b - w.baseLeaf) = false := by
    unfold SlidingWindow.isSpent at hUnspentB
    have h1 : ¬ (b < w.baseLeaf) := by omega
    have h2 : b - w.baseLeaf < 256 := by omega
    simpa [h1, h2] using hUnspentB
  have hAbit : w.spentBits.getLsbD (a - w.baseLeaf) = false := by
    unfold SlidingWindow.isSpent at hUnspentA
    have h1 : ¬ (a < w.baseLeaf) := by omega
    have h2 : a - w.baseLeaf < 256 := by omega
    simpa [h1, h2] using hUnspentA
  let w₁ := SlidingWindow.compact
    { baseLeaf := w.baseLeaf, spentBits := w.spentBits ||| (1#256 <<< (b - w.baseLeaf)) }
  have hAccB : w.acceptLeaf maxLeaves b = some w₁ := by
    unfold SlidingWindow.acceptLeaf maxEpochJump
    have hc1 : ¬ (maxLeaves ≤ b) := by omega
    have hc2 : ¬ (b < w.baseLeaf) := by omega
    have hc3 : ¬ (w.frontier + 256 ≤ b) := by omega
    have hc4 : b - w.baseLeaf < 256 := by omega
    simp only [hc1, hc2, hc3, hc4, ↓reduceIte, hBbit, Bool.false_eq_true]
    rfl
  have hW1UnspentA : w₁.isSpent a = false := by
    dsimp only [w₁]
    rw [isSpent_compact]
    unfold SlidingWindow.isSpent
    have h1 : ¬ (a < w.baseLeaf) := by omega
    have h2 : a - w.baseLeaf < 256 := by omega
    have h3 : b - w.baseLeaf < 256 := by omega
    have hNe : a - w.baseLeaf ≠ b - w.baseLeaf := by omega
    simp only [h1, h2, decide_false, decide_true, Bool.false_or, Bool.true_and,
      BitVec.getLsbD_or, hAbit, getLsbD_one_shl (b - w.baseLeaf) (a - w.baseLeaf) h3,
      decide_eq_false hNe, Bool.false_or]
  have hW1BaseLeA : w₁.baseLeaf ≤ a := by
    match Nat.lt_or_ge a w₁.baseLeaf with
    | Or.inl hlt =>
      have hT : w₁.isSpent a = true := by unfold SlidingWindow.isSpent; simp [hlt]
      rw [hT] at hW1UnspentA
      cases hW1UnspentA
    | Or.inr hge => exact hge
  have hW1BaseGe : w.baseLeaf ≤ w₁.baseLeaf := by
    dsimp only [w₁, SlidingWindow.compact]; omega
  have hW1Front := frontier_ge_base w₁
  have hW1Abit : w₁.spentBits.getLsbD (a - w₁.baseLeaf) = false := by
    unfold SlidingWindow.isSpent at hW1UnspentA
    have h1 : ¬ (a < w₁.baseLeaf) := by omega
    have h2 : a - w₁.baseLeaf < 256 := by omega
    simpa [h1, h2] using hW1UnspentA
  let w₂ := SlidingWindow.compact
    { baseLeaf := w₁.baseLeaf, spentBits := w₁.spentBits ||| (1#256 <<< (a - w₁.baseLeaf)) }
  have hAccA : w₁.acceptLeaf maxLeaves a = some w₂ := by
    unfold SlidingWindow.acceptLeaf maxEpochJump
    have hc1 : ¬ (maxLeaves ≤ a) := by omega
    have hc2 : ¬ (a < w₁.baseLeaf) := by omega
    have hc3 : ¬ (w₁.frontier + 256 ≤ a) := by omega
    have hc4 : a - w₁.baseLeaf < 256 := by omega
    simp only [hc1, hc2, hc3, hc4, ↓reduceIte, hW1Abit, Bool.false_eq_true]
    rfl
  exact ⟨w₁, w₂, hAccB, hW1UnspentA, hAccA⟩

/-- **Theorem 7 (`slidingWindow_rejects_tree_exhaustion_jump`)**:
    Any single leaf jumping `>= maxEpochJump` (`256`) leaves past `frontier` is unconditionally
    rejected — preventing single-signature tree exhaustion griefing! -/
theorem slidingWindow_rejects_tree_exhaustion_jump (w : SlidingWindow) (maxLeaves leaf : Nat)
    (hJump : w.frontier + maxEpochJump ≤ leaf) :
    w.acceptLeaf maxLeaves leaf = none := by
  unfold SlidingWindow.acceptLeaf
  split; · rfl
  split; · rfl
  simp [hJump]

/-- Legacy unbounded `bind_consensus_slot` rule (`nextEpoch := leaf + 1` whenever `nextEpoch ≤ leaf < maxLeaves`). -/
def acceptUnbounded (nextEpoch maxLeaves leaf : Nat) : Option Nat :=
  if nextEpoch ≤ leaf ∧ leaf < maxLeaves then some (leaf + 1) else none

private theorem highestBitBelow_zero : ∀ k : Nat, highestBitBelow (0#256) k = none
  | 0 => rfl
  | k + 1 => by
    unfold highestBitBelow
    simp [highestBitBelow_zero k]

/-- **Negative Tooth 4 (`tooth_unbounded_bind_burns_and_exhausts`)**:
    Proves why legacy unbounded `bind_consensus_slot` fails on Solana treasuries:
    1. Landing `leaf = 11` first permanently burns `leaf = 10` (`acceptUnbounded 12 1024 10 = none`).
    2. A single signature at `leaf = 1023` exhausts the entire `1024`-leaf tree in 1 tx
       (`acceptUnbounded 1024 1024 x = none` for every `x < 1024`), whereas `SlidingWindow.empty`
       rejects `leaf = 1023` outright! -/
theorem tooth_unbounded_bind_burns_and_exhausts :
    (acceptUnbounded 0 1024 11 = some 12 ∧ acceptUnbounded 12 1024 10 = none) ∧
    (acceptUnbounded 0 1024 1023 = some 1024 ∧
      (∀ x < 1024, acceptUnbounded 1024 1024 x = none) ∧
      SlidingWindow.empty.acceptLeaf 1024 1023 = none) := by
  refine ⟨⟨by decide, by decide⟩, by decide, fun x hx => ?_, ?_⟩
  · unfold acceptUnbounded
    have : ¬ (1024 ≤ x ∧ x < 1024) := by omega
    simp [this]
  · apply slidingWindow_rejects_tree_exhaustion_jump
    have hF : SlidingWindow.empty.frontier = 0 := by
      unfold SlidingWindow.frontier SlidingWindow.empty
      rw [highestBitBelow_zero 256]
    rw [hF]
    decide

/-! ## 6. Anchored `BeltLatch` Reopen Safety (Refusing Unenrolled & Rolled-Back Genesis Anchors) -/

/-- External monotone anchor checkpoint binding `(walSeq, highWater, stateDigest)`. -/
structure AnchorCheckpoint where
  walSeq : Nat
  highWater : Nat
  digest : Nat
  deriving DecidableEq

/-- Standing reported by an independent external monotone anchor. -/
inductive AnchorStanding where
  | unenrolled
  | enrolled (cp : AnchorCheckpoint)
  deriving DecidableEq

/-- Persisted WAL snapshot loaded from local storage. -/
structure WalSnapshot where
  walSeq : Nat
  highWater : Nat
  digest : Nat
  deriving DecidableEq

/-- Hardened `openExistingAnchored`:
    - Refuses uninitialized WAL (`walSeq = 0`).
    - **Unconditionally refuses `AnchorStanding.unenrolled`** (even on untouched genesis WAL
      `walSeq = 1, highWater = 0` — closing the genesis-snapshot rollback hole!).
    - Refuses any rollback (`wal.highWater < cp.highWater ∨ wal.walSeq < cp.walSeq`) or
      equal-sequence state substitution (`wal.walSeq = cp.walSeq ∧ wal.digest ≠ cp.digest`). -/
def openExistingAnchored (wal : WalSnapshot) (standing : AnchorStanding) : Option AnchorCheckpoint :=
  if wal.walSeq == 0 then none
  else
    match standing with
    | .unenrolled => none
    | .enrolled cp =>
      if wal.highWater < cp.highWater || wal.walSeq < cp.walSeq ||
         (wal.walSeq == cp.walSeq && wal.digest != cp.digest) then
        none
      else
        some { walSeq := wal.walSeq, highWater := wal.highWater, digest := wal.digest }

/-- **Theorem 8 (`openExistingAnchored_refuses_unenrolled`)**:
    `openExistingAnchored` unconditionally refuses `AnchorStanding.unenrolled` for EVERY WAL
    snapshot — including a restored untouched genesis snapshot `(walSeq = 1, highWater = 0)`! -/
theorem openExistingAnchored_refuses_unenrolled (wal : WalSnapshot) :
    openExistingAnchored wal .unenrolled = none := by
  unfold openExistingAnchored
  split <;> rfl

/-- **Theorem 9 (`openExistingAnchored_refuses_rollback`)**:
    Any storage rollback (`wal.highWater < cp.highWater`, `wal.walSeq < cp.walSeq`, or equal-seq
    digest fork) is unconditionally refused! -/
theorem openExistingAnchored_refuses_rollback (wal : WalSnapshot) (cp : AnchorCheckpoint)
    (hBad : wal.highWater < cp.highWater ∨ wal.walSeq < cp.walSeq ∨
      (wal.walSeq = cp.walSeq ∧ wal.digest ≠ cp.digest)) :
    openExistingAnchored wal (.enrolled cp) = none := by
  unfold openExistingAnchored
  split
  · rfl
  · rcases hBad with h1 | h2 | ⟨h3, h4⟩
    · simp [h1]
    · simp [h2]
    · simp [h3, bne_iff_ne, h4]

/-- **Theorem 10 (`openExistingAnchored_monotone_checkpoint`)**:
    Whenever `openExistingAnchored` succeeds against an enrolled anchor `cp`, the resulting
    checkpoint preserves monotonicity (`cp.highWater ≤ cp'.highWater ∧ cp.walSeq ≤ cp'.walSeq`). -/
theorem openExistingAnchored_monotone_checkpoint (wal : WalSnapshot) (cp cp' : AnchorCheckpoint)
    (hOk : openExistingAnchored wal (.enrolled cp) = some cp') :
    cp.highWater ≤ cp'.highWater ∧ cp.walSeq ≤ cp'.walSeq := by
  unfold openExistingAnchored at hOk
  by_cases hz : (wal.walSeq == 0) = true
  · simp [hz] at hOk
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hBad : (decide (wal.highWater < cp.highWater) || decide (wal.walSeq < cp.walSeq) ||
        (wal.walSeq == cp.walSeq && wal.digest != cp.digest)) = true
    · simp [hBad] at hOk
    · simp only [hBad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hOk
      subst hOk
      have h1 : ¬ (wal.highWater < cp.highWater) := by
        intro hc; exact hBad (by simp [hc])
      have h2 : ¬ (wal.walSeq < cp.walSeq) := by
        intro hc; exact hBad (by simp [hc])
      dsimp only
      omega

/-- Broken legacy reopen that silently re-enrolls `.unenrolled` when `walSeq = 1 ∧ highWater = 0`. -/
def brokenPermissiveReopen (wal : WalSnapshot) (standing : AnchorStanding) : Option AnchorCheckpoint :=
  match standing with
  | .unenrolled =>
    if wal.walSeq == 1 && wal.highWater == 0 then
      some { walSeq := 1, highWater := 0, digest := wal.digest }
    else none
  | .enrolled cp => openExistingAnchored wal (.enrolled cp)

/-- **Negative Tooth 5 (`tooth_permissive_genesis_reopen_allows_rollback`)**:
    Restoring a genesis WAL snapshot `(walSeq = 1, highWater = 0)` alongside a wiped/unmounted
    anchor (`.unenrolled`) fools `brokenPermissiveReopen` into re-opening leaf `0`, whereas
    `openExistingAnchored` strictly refuses it! -/
theorem tooth_permissive_genesis_reopen_allows_rollback (genesisDigest : Nat) :
    let restoredGenesis : WalSnapshot := ⟨1, 0, genesisDigest⟩
    brokenPermissiveReopen restoredGenesis .unenrolled = some ⟨1, 0, genesisDigest⟩ ∧
    openExistingAnchored restoredGenesis .unenrolled = none :=
  ⟨rfl, rfl⟩

end Dsig.Crypto.CutTheHash

#assert_std_axioms
  Dsig.Crypto.CutTheHash.qsum_bij_eq
  Dsig.Crypto.CutTheHash.finXor_involutive
  Dsig.Crypto.CutTheHash.cutTheHash_abort_zero_secret_leakage
  Dsig.Crypto.CutTheHash.countPred_le
  Dsig.Crypto.CutTheHash.countPred_and_add_n_ge
  Dsig.Crypto.CutTheHash.exists_outside_bad
  Dsig.Crypto.CutTheHash.quorum_intersection_has_honest_witness
  Dsig.Crypto.CutTheHash.beltLatch_disjoint_leases_under_byzantine_minority
  Dsig.Crypto.CutTheHash.gf256Mul_xor_distrib
  Dsig.Crypto.CutTheHash.cutTheHash_jorts_signature_identical
  Dsig.Crypto.CutTheHash.tooth_beltLatch_split_brain_when_2t_le_N_plus_f
  Dsig.Crypto.CutTheHash.tooth_malformed_mac_share_triggers_abort
  Dsig.Crypto.CutTheHash.tooth_unblinded_early_open_leaks_secret
  Dsig.Crypto.CutTheHash.isSpent_compact
  Dsig.Crypto.CutTheHash.slidingWindow_isSpent_monotone
  Dsig.Crypto.CutTheHash.slidingWindow_rejects_spent
  Dsig.Crypto.CutTheHash.slidingWindow_no_double_spend
  Dsig.Crypto.CutTheHash.slidingWindow_out_of_order_no_burn
  Dsig.Crypto.CutTheHash.slidingWindow_rejects_tree_exhaustion_jump
  Dsig.Crypto.CutTheHash.tooth_unbounded_bind_burns_and_exhausts
  Dsig.Crypto.CutTheHash.openExistingAnchored_refuses_unenrolled
  Dsig.Crypto.CutTheHash.openExistingAnchored_refuses_rollback
  Dsig.Crypto.CutTheHash.openExistingAnchored_monotone_checkpoint
  Dsig.Crypto.CutTheHash.tooth_permissive_genesis_reopen_allows_rollback
