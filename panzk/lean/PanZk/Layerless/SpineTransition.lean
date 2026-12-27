import Dsig.Digest50
import PanZk.Zkvm.SortedGapNft

/-!
# `PanZk.Layerless.SpineTransition` — the pruned spine state and its one transition

The spine holds only what Tier 2 (`NecessityLaws`) forces into common knowledge:

```
NecessityState = (tctRoot, nftRoot, nftNextFree, eraRing, feeExcess, height, cumWork,
                  weightRegistryRoot, mortalRing)
```

There is no hibernation tree and no resurrection bitmap. Fungible balances live in the
append-only note tree, whose leaves never mutate. The spine stores one root for that tree, so no
public account cell can expire. The nullifier set is the run-grouped sorted-gap tree of
`PanZk.Zkvm.SortedGapNft`, and the transition calls its verified `verifyBatchInsert`.

Every shielded turn reaches the spine as one `TurnEnvelope` with a bucket-fixed silhouette:
`(nfs, cms, eraIdx, bucket, proofDigest)`. The envelope has no fee field. The fee is a function of
`(era, bucket)` fixed when the era opens, so the prover knows it before proving and there is no
refund note.

Main results:
* `rho_distinct_or_collision`, `nf_distinct_or_collision`: output nullifiers derived as
  `ρ_j = H("RHO" ‖ nf_in₀ ‖ j)`, `nf = H("NF" ‖ nk ‖ ρ)` are pairwise distinct across all turns, or
  an explicit hash collision is returned. Uniqueness of `nf_in₀` comes from the sorted-gap tree
  (`heads_nodup_of_flatten_nodup`), and nothing depends on a producer-assigned position
  (`nf_reorg_invariant`, against `pos_nf_reorg_fragile`).
* `excessAfter_eq`, `price_path_independent`, `bounded_excess_mean_usage`: one signed excess
  counter telescopes exactly. Any two histories with the same total usage price identically, and
  bounded excess forces mean usage to the target. `multiplicative_update_drifts` is the
  stepwise-multiplicative rule failing the same round trip.
* `miner_self_stuff_strictly_negative` (100% burn) vs `unburned_self_stuff_free`.
* `envelope_fee_uniform`: the fee is the same for every envelope of one `(era, bucket)`.
* `spineStep_*`: the transition advances height, telescopes the fee excess, never decreases
  cumulative work, verifies every turn at its era-pinned fee, and, through
  `batch_insert_sound_or_collision`, inserts only fresh nullifiers or exhibits a Merkle collision.
-/

namespace PanZk.Layerless.Spine

open PanZk.Zkvm.SortedGapNft

set_option autoImplicit false
set_option linter.deprecated false

/-! ## 1. Words and digests -/

/-- Canonical 400-bit `TurboSHAKE256` digest (re-exporting `Dsig.Digest50`). -/
abbrev Digest50 := Dsig.Digest50

/-- Cumulative work counter. -/
abbrev UInt128 := BitVec 128

/-! ## 2. State, era ring and envelope -/

/-- The era clock. `anchors` holds recent `(TCT root at era start, fee excess at era start)`,
most recent first. -/
structure EraRing where
  era : UInt64
  anchors : List (Digest50 × Int64)
  deriving Repr

/-- Consensus commitment to one `expiryEra`-bucketed mortal `SortedGapNft` tree. -/
structure MortalBucketCommit where
  expiryEra : UInt64
  nftRoot : Digest50
  nftNextFree : UInt64
  deriving DecidableEq, Repr

/-- Consensus-level `ERA`-windowed ring of live mortal nullifier bucket commitments
(`expiryEra ≥ currentEra`). Expired buckets are evicted to `0` bytes on era advancement. -/
structure MortalRingCommit where
  buckets : List MortalBucketCommit := []
  deriving DecidableEq, Repr

def MortalRingCommit.lookup (r : MortalRingCommit) (exp : UInt64) : Option MortalBucketCommit :=
  r.buckets.find? fun b => b.expiryEra == exp

/-- Insert a bucket before the first bucket of a later expiry era. On a list ordered by
ascending `expiryEra` the result is ordered too (`insertByEra_ascending`). -/
def MortalRingCommit.insertByEra : List MortalBucketCommit → MortalBucketCommit →
    List MortalBucketCommit
  | [], nb => [nb]
  | b :: bs, nb =>
    if nb.expiryEra.toNat < b.expiryEra.toNat then nb :: b :: bs
    else b :: MortalRingCommit.insertByEra bs nb

/-- Replace the bucket of `nb`'s expiry era, or insert `nb` in expiry order. The ring is kept in
ascending `expiryEra` order (`spineStep_mortalRing_ascending`), the order in which
`panzk_zkvm::layerless_spine::MortalNullifierRing::commit` lists it and `MortalRingCommit::digest`
hashes it (`panzk/docs/DRIFT_LEDGER.md`, S-2). -/
def MortalRingCommit.upsert (r : MortalRingCommit) (nb : MortalBucketCommit) : MortalRingCommit :=
  if r.buckets.any (fun b => b.expiryEra == nb.expiryEra) then
    { buckets := r.buckets.map fun b => if b.expiryEra == nb.expiryEra then nb else b }
  else
    { buckets := MortalRingCommit.insertByEra r.buckets nb }

/-- Evict every mortal bucket strictly older than `newEra` (`expiryEra < newEra`) to `0` bytes. -/
def MortalRingCommit.evictExpired (r : MortalRingCommit) (newEra : UInt64) : MortalRingCommit :=
  { buckets := r.buckets.filter fun b => decide (newEra.toNat ≤ b.expiryEra.toNat) }

structure NecessityState where
  tctRoot : Digest50
  nftRoot : Digest50
  nftNextFree : UInt64
  eraRing : EraRing
  feeExcess : Int64
  height : UInt64
  cumWork : UInt128
  weightRegistryRoot : Digest50
  mortalRing : MortalRingCommit := {}

inductive EnvelopeBucket where
  | small
  | large
  deriving DecidableEq, Repr

/-- Legs per side of a bucket. -/
def EnvelopeBucket.k : EnvelopeBucket → Nat
  | .small => 2
  | .large => 8

structure TurnEnvelope where
  nfs : Array Digest50
  cms : Array Digest50
  eraIdx : UInt8
  bucket : EnvelopeBucket
  proofDigest : Digest50
  /-- `none` = eternal bearer note routed to permanent `SortedGapNft`;
      `some exp` = mortal authority routed to bucket `exp` of `MortalNullifierRing`. -/
  expiryEra : Option UInt64 := none

def TurnEnvelope.wellShaped (t : TurnEnvelope) : Bool :=
  t.nfs.size == t.bucket.k && t.cms.size == t.bucket.k

/-- What an observer sees of an envelope besides opaque digests, including `expiryEra`
(carried in the clear for mortal-bucket routing). -/
def TurnEnvelope.silhouette (t : TurnEnvelope) :
    EnvelopeBucket × Nat × Nat × UInt8 × Option UInt64 :=
  (t.bucket, t.nfs.size, t.cms.size, t.eraIdx, t.expiryEra)

/-- **Uniform silhouette (`silhouette_uniform`).** Two well-shaped envelopes of one bucket, era,
and expiry bucket are indistinguishable apart from their digests. -/
theorem silhouette_uniform (t₁ t₂ : TurnEnvelope) (h₁ : t₁.wellShaped = true)
    (h₂ : t₂.wellShaped = true) (hb : t₁.bucket = t₂.bucket) (he : t₁.eraIdx = t₂.eraIdx)
    (hexp : t₁.expiryEra = t₂.expiryEra) :
    t₁.silhouette = t₂.silhouette := by
  simp only [TurnEnvelope.wellShaped, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
  simp only [TurnEnvelope.silhouette, h₁.1, h₁.2, h₂.1, h₂.2, hb, he, hexp]

/-- **Honest silhouette tooth (`tooth_distinct_expiry_distinguishes_silhouette`).** Because
`expiryEra` rides in the clear, envelopes routed to different mortal buckets have distinct
silhouettes; anonymity sets are thickened by coarse bucket quantization (`mortalBucketStride`). -/
theorem tooth_distinct_expiry_distinguishes_silhouette (t₁ t₂ : TurnEnvelope)
    (hne : t₁.expiryEra ≠ t₂.expiryEra) : t₁.silhouette ≠ t₂.silhouette := by
  intro h
  simp only [TurnEnvelope.silhouette, Prod.mk.injEq] at h
  exact hne h.2.2.2.2

/-! ## 3. Reorg-invariant nullifier derivation -/

/-- Domain tags `"RHO"` and `"NF"`. -/
def tagRho : List UInt8 := [82, 72, 79]
def tagNf : List UInt8 := [78, 70]

/-- `"RHO" ‖ nf_in₀ ‖ j` with the output slot `j < 256` as one byte (a bucket has at most 8). -/
def encRho (nf0 : Digest50) (j : Nat) : List UInt8 :=
  tagRho ++ Dsig.Digest50.toLeBytes nf0 ++ [UInt8.ofNat j]

/-- `"NF" ‖ nk ‖ ρ`. -/
def encNf (nk rho : Digest50) : List UInt8 :=
  tagNf ++ Dsig.Digest50.toLeBytes nk ++ Dsig.Digest50.toLeBytes rho

def rhoOf (H : List UInt8 → Digest50) (nf0 : Digest50) (j : Nat) : Digest50 := H (encRho nf0 j)

def nfOf (H : List UInt8 → Digest50) (nk rho : Digest50) : Digest50 := H (encNf nk rho)

theorem encRho_inj {a b : Digest50} {i j : Nat} (hi : i < 256) (hj : j < 256)
    (h : encRho a i = encRho b j) : a = b ∧ i = j := by
  simp only [encRho, tagRho, List.cons_append, List.cons.injEq, true_and,
    List.nil_append] at h
  have hl : (Dsig.Digest50.toLeBytes a).length = (Dsig.Digest50.toLeBytes b).length := by simp
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  refine ⟨Dsig.Digest50.toLeBytes_inj h1, ?_⟩
  simp only [List.cons.injEq, and_true] at h2
  have := congrArg UInt8.toNat h2
  rw [UInt8.toNat_ofNat_of_lt' hi, UInt8.toNat_ofNat_of_lt' hj] at this
  exact this

theorem encNf_inj {a b c d : Digest50} (h : encNf a c = encNf b d) : a = b ∧ c = d := by
  simp only [encNf, tagNf, List.cons_append, List.cons.injEq, true_and,
    List.nil_append] at h
  have hl : (Dsig.Digest50.toLeBytes a).length = (Dsig.Digest50.toLeBytes b).length := by simp
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  exact ⟨Dsig.Digest50.toLeBytes_inj h1, Dsig.Digest50.toLeBytes_inj h2⟩

/-- **Distinct `(nf_in₀, j)` give distinct `ρ`, or a collision (`rho_distinct_or_collision`).** -/
def rho_distinct_or_collision (H : List UInt8 → Digest50) (a b : Digest50) (i j : Nat)
    (hi : i < 256) (hj : j < 256) (hne : (a, i) ≠ (b, j)) :
    PLift (rhoOf H a i ≠ rhoOf H b j) ⊕ Dsig.Digest50.Collision H :=
  if heq : rhoOf H a i = rhoOf H b j then
    .inr ⟨encRho a i, encRho b j, fun e => by
      obtain ⟨h1, h2⟩ := encRho_inj hi hj e
      exact hne (by rw [h1, h2]), heq⟩
  else .inl ⟨heq⟩

/-- **Distinct output slots give distinct nullifiers, or a collision
(`nf_distinct_or_collision`).** The spending key `nk` may be shared or not. -/
def nf_distinct_or_collision (H : List UInt8 → Digest50) (nk nk' a b : Digest50) (i j : Nat)
    (hi : i < 256) (hj : j < 256) (hne : (a, i) ≠ (b, j)) :
    PLift (nfOf H nk (rhoOf H a i) ≠ nfOf H nk' (rhoOf H b j)) ⊕ Dsig.Digest50.Collision H :=
  match rho_distinct_or_collision H a b i j hi hj hne with
  | .inr c => .inr c
  | .inl ⟨hrho⟩ =>
    if heq : nfOf H nk (rhoOf H a i) = nfOf H nk' (rhoOf H b j) then
      .inr ⟨encNf nk (rhoOf H a i), encNf nk' (rhoOf H b j), fun e => hrho (encNf_inj e).2, heq⟩
    else .inl ⟨heq⟩

/-- **First inputs of distinct turns are distinct (`heads_nodup_of_flatten_nodup`).** If the
nullifiers of a history are pairwise distinct (what `batch_insert_preserves_partition` gives
across blocks), then so are the turns' first input nullifiers. -/
theorem heads_nodup_of_flatten_nodup {β : Type} :
    ∀ (turns : List (List β)), (∀ t ∈ turns, t ≠ []) → turns.flatten.Nodup →
      (turns.map fun t => t.head?).Nodup
  | [], _, _ => List.nodup_nil
  | t :: ts, hne, hnd => by
    simp only [List.flatten_cons] at hnd
    rw [List.nodup_append] at hnd
    obtain ⟨_, hnd2, hdisj⟩ := hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, heads_nodup_of_flatten_nodup ts (fun u hu => hne u (List.mem_cons_of_mem _ hu)) hnd2⟩
    intro hmem
    obtain ⟨u, hu, hequ⟩ := List.mem_map.mp hmem
    obtain ⟨x, tx, rfl⟩ := List.exists_cons_of_ne_nil (hne t List.mem_cons_self)
    obtain ⟨y, uy, rfl⟩ := List.exists_cons_of_ne_nil (hne u (List.mem_cons_of_mem _ hu))
    simp only [List.head?_cons, Option.some.injEq] at hequ
    exact hdisj x List.mem_cons_self y (List.mem_flatten.mpr ⟨_, hu, List.mem_cons_self⟩) hequ.symm

/-- An output's nullifier: a function of `(nk, nf_in₀, j)` only. -/
def outputNf (H : List UInt8 → Digest50) (nk nf0 : Digest50) (j : Nat) : Digest50 :=
  nfOf H nk (rhoOf H nf0 j)

/-- **Reorg invariance (`nf_reorg_invariant`).** Reordering turns (any permutation, as a reorg
that re-includes them in a different order produces) permutes the derived nullifiers and changes
none of them. -/
theorem nf_reorg_invariant (H : List UInt8 → Digest50) (outs outs' : List (Digest50 × Digest50 × Nat))
    (h : outs.Perm outs') :
    (outs.map fun o => outputNf H o.1 o.2.1 o.2.2).Perm (outs'.map fun o => outputNf H o.1 o.2.1 o.2.2) :=
  h.map _

/-- The position-bound derivation `nf = H("NF" ‖ nk ‖ ρ ‖ pos)` that this design replaces. -/
def posNf (H : List UInt8 → Digest50) (nk rho : Digest50) (pos : Nat) : Digest50 :=
  H (encNf nk rho ++ [UInt8.ofNat pos])

/-- **A producer-assigned position makes nullifiers reorg-fragile (`pos_nf_reorg_fragile`).** For
any hash that separates the two encodings, re-including the same note at another position changes
its nullifier, invalidating pre-built spends. -/
theorem pos_nf_reorg_fragile (H : List UInt8 → Digest50) (nk rho : Digest50) (p q : Nat)
    (hsep : H (encNf nk rho ++ [UInt8.ofNat p]) ≠ H (encNf nk rho ++ [UInt8.ofNat q])) :
    posNf H nk rho p ≠ posNf H nk rho q := hsep

/-! ## 4. One burned, era-pinned scalar fee per bucket -/

/-- Integer Taylor accumulation of `factor · e^(num/den)` with explicit fuel. -/
def fakeExpAux (num den : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, out => out
  | fuel + 1, i, acc, out =>
    if acc = 0 then out else fakeExpAux num den fuel (i + 1) (acc * num / (den * i)) (out + acc)

def fakeExpNat (factor num den : Nat) : Nat := fakeExpAux num den 128 1 (factor * den) 0 / den

/-- Signed exponent: `factor · e^(x/den)`, with `e^(-y) = factor² / (factor · e^y)`. No clamp at
zero and no floor. -/
def fakeExp (factor : Nat) (x : Int) (den : Nat) : Nat :=
  if 0 ≤ x then fakeExpNat factor x.toNat den
  else factor * factor / max 1 (fakeExpNat factor (-x).toNat den)

theorem fakeExpAux_ge (num den : Nat) :
    ∀ fuel i acc out, out ≤ fakeExpAux num den fuel i acc out
  | 0, _, _, _ => Nat.le_refl _
  | fuel + 1, i, acc, out => by
    simp only [fakeExpAux]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right _ _) (fakeExpAux_ge num den fuel _ _ _)

theorem fakeExpNat_ge (factor num den : Nat) (hden : 0 < den) : factor ≤ fakeExpNat factor num den := by
  unfold fakeExpNat
  apply (Nat.le_div_iff_mul_le hden).mpr
  rw [fakeExpAux.eq_2]
  split
  · rename_i h
    rcases Nat.mul_eq_zero.mp h with h | h
    · subst h; simp
    · omega
  · have := fakeExpAux_ge num den 127 (1 + 1) (factor * den * num / (den * 1)) (0 + factor * den)
    omega

/-- With a positive base fee the price at nonnegative excess is positive. -/
theorem fakeExp_pos (factor den : Nat) (hf : 0 < factor) (hden : 0 < den) (x : Int) (hx : 0 ≤ x) :
    0 < fakeExp factor x den := by
  unfold fakeExp
  rw [if_pos hx]
  exact Nat.lt_of_lt_of_le hf (fakeExpNat_ge factor _ den hden)

/-- The signed excess after a sequence of block usages `gs` against target `T`. -/
def excessAfter (e0 T : Int) : List Int → Int
  | [] => e0
  | g :: gs => excessAfter (e0 + (g - T)) T gs

/-- **Exact telescoping (`excessAfter_eq`).** -/
theorem excessAfter_eq (T : Int) : ∀ (e0 : Int) (gs : List Int),
    excessAfter e0 T gs = e0 + gs.sum - T * gs.length
  | e0, [] => by simp [excessAfter]
  | e0, g :: gs => by
    rw [excessAfter, excessAfter_eq T (e0 + (g - T)) gs]
    simp only [List.sum_cons, List.length_cons]
    push_cast
    rw [Int.mul_add, Int.mul_one]
    omega

/-- **Path independence (`price_path_independent`).** Two block histories of equal length and
equal total usage end at the same excess, hence the same price, whatever the order or the
per-block split. -/
theorem price_path_independent (factor den : Nat) (e0 T : Int) (gs gs' : List Int)
    (hlen : gs.length = gs'.length) (hsum : gs.sum = gs'.sum) :
    fakeExp factor (excessAfter e0 T gs) den = fakeExp factor (excessAfter e0 T gs') den := by
  rw [excessAfter_eq, excessAfter_eq, hlen, hsum]

/-- **Bounded excess pins mean usage to the target (`bounded_excess_mean_usage`).** If the
excess stays within `±B`, total usage over `N` blocks is within `2B` of `N·T`. The average
deviation from the target is `O(B/N)`: no stationary bias. -/
theorem bounded_excess_mean_usage (e0 T B : Int) (gs : List Int)
    (h0 : -B ≤ e0 ∧ e0 ≤ B) (hN : -B ≤ excessAfter e0 T gs ∧ excessAfter e0 T gs ≤ B) :
    -(2 * B) ≤ gs.sum - T * gs.length ∧ gs.sum - T * gs.length ≤ 2 * B := by
  rw [excessAfter_eq] at hN
  omega

/-- A stepwise multiplicative update `b' = b · (7T + g) / (8T)`, the `d = 1/8` linear rule. -/
def mulStep (T b g : Nat) : Nat := b * (7 * T + g) / (8 * T)

/-- **The multiplicative rule drifts (`multiplicative_update_drifts`).** One full block and one
empty block average exactly the target, yet the price falls from `6400` to `6300`. The telescoped
excess returns to its start, so its price is unchanged. -/
theorem multiplicative_update_drifts :
    mulStep 100 (mulStep 100 6400 200) 0 = 6300 ∧
      excessAfter 0 100 [200, 0] = 0 ∧
      fakeExp 1000 (excessAfter 0 100 [200, 0]) 800 = fakeExp 1000 0 800 := by
  decide

/-- Miner payoff from filling its own block with `g` units at price `p`, when `burnBps` basis
points of every fee are burned and the rest is paid to the block producer. -/
def selfStuffPayoff (burnBps p g : Nat) : Int := ((p * g * (10000 - burnBps) / 10000 : Nat) : Int) - p * g

/-- **Burning the whole fee makes self-stuffing strictly costly
(`miner_self_stuff_strictly_negative`).** -/
theorem miner_self_stuff_strictly_negative (p g : Nat) (hp : 0 < p) (hg : 0 < g) :
    selfStuffPayoff 10000 p g < 0 := by
  simp only [selfStuffPayoff, Nat.sub_self, Nat.mul_zero, Nat.zero_div, Int.natCast_zero]
  have : 0 < p * g := Nat.mul_pos hp hg
  omega

/-- Without the burn the producer pays itself and stuffing is free. -/
theorem unburned_self_stuff_free (p g : Nat) : selfStuffPayoff 0 p g = 0 := by
  simp [selfStuffPayoff]

/-! ## 5. The transition (with mortal nullifier routing & intra-batch cut-elimination) -/

/-- Little-endian `k`-byte encoding of a natural number (matching Rust `to_le_bytes`). -/
def natLeBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, x => UInt8.ofNat (x % 256) :: natLeBytes k (x / 256)

/-- Inverse little-endian byte decoder into `Nat`. -/
def leBytesNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leBytesNat bs

theorem natLeBytes_length (k x : Nat) : (natLeBytes k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [natLeBytes, ih]

theorem leBytesNat_natLeBytes (k x : Nat) : leBytesNat (natLeBytes k x) = x % (256 ^ k) := by
  induction k generalizing x with
  | zero => simp [natLeBytes, leBytesNat, Nat.mod_one]
  | succ k ih =>
    simp only [natLeBytes, leBytesNat, ih]
    have hlt : x % 256 < 256 := Nat.mod_lt x (by decide)
    rw [UInt8.toNat_ofNat_of_lt' hlt]
    have hpowPos : 0 < 256 ^ k := Nat.pow_pos (by decide)
    have hdiv1 : 256 * (x / 256) + x % 256 = x := Nat.div_add_mod x 256
    have hdiv2 : 256 ^ k * (x / 256 / 256 ^ k) + x / 256 % 256 ^ k = x / 256 :=
      Nat.div_add_mod (x / 256) (256 ^ k)
    have hlt2 : x / 256 % 256 ^ k < 256 ^ k := Nat.mod_lt _ hpowPos
    have hpowSucc : 256 ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ 256 k
    have hDecomp :
        x = 256 ^ (k + 1) * (x / 256 / 256 ^ k) + (x % 256 + 256 * (x / 256 % 256 ^ k)) := by
      have h1 : 256 * (x / 256) =
          256 ^ (k + 1) * (x / 256 / 256 ^ k) + 256 * (x / 256 % 256 ^ k) := by
        rw [hpowSucc]
        have := congrArg (256 * ·) hdiv2
        rw [Nat.mul_add] at this
        have hAssoc : 256 * (256 ^ k * (x / 256 / 256 ^ k)) =
            256 ^ k * 256 * (x / 256 / 256 ^ k) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ k)]
        rw [hAssoc] at this
        exact this.symm
      omega
    have hRemLt : x % 256 + 256 * (x / 256 % 256 ^ k) < 256 ^ (k + 1) := by
      rw [hpowSucc]
      have hmul : 256 * (x / 256 % 256 ^ k + 1) ≤ 256 * 256 ^ k :=
        Nat.mul_le_mul_left 256 hlt2
      have hcomm : 256 * 256 ^ k = 256 ^ k * 256 := Nat.mul_comm _ _
      omega
    have hEq := congrArg (· % 256 ^ (k + 1)) hDecomp
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hRemLt] at hEq
    exact hEq.symm

/-- Domain tag `"EPH_NOTE_V1"` for authenticated intra-batch ephemeral note commitments. -/
def tagEphemeralNote : List UInt8 := [69, 80, 72, 95, 78, 79, 84, 69, 95, 86, 49]

/-- Canonical preimage `"EPH_NOTE_V1" ‖ asset_le8 ‖ amount_le8 ‖ nf_50 ‖ salt_le32`. -/
def encEphemeralNote (asset amount : UInt64) (nf : Digest50) (salt : BitVec 256) : List UInt8 :=
  tagEphemeralNote ++ natLeBytes 8 asset.toNat ++ natLeBytes 8 amount.toNat ++
    Dsig.Digest50.toLeBytes nf ++ natLeBytes 32 salt.toNat

/-- Authenticated ephemeral note commitment binding `(asset, amount, nf, salt)` without exposing `nk`. -/
def ephemeralNoteCm (H : List UInt8 → Digest50) (asset amount : UInt64)
    (nf : Digest50) (salt : BitVec 256) : Digest50 :=
  H (encEphemeralNote asset amount nf salt)

/-- Authenticated intra-batch ephemeral note link cancelling output
`turns[producerTurn].cms[producerOutSlot]` against input
`turns[consumerTurn].nfs[consumerInSlot]` within the same spine block. -/
structure EphemeralLink where
  producerTurn : Nat
  producerOutSlot : Nat
  consumerTurn : Nat
  consumerInSlot : Nat
  cm : Digest50
  nf : Digest50
  asset : UInt64
  amount : UInt64
  salt : BitVec 256
  deriving DecidableEq, Repr

/-- Run-grouped `SortedGapNft` batch proof for one mortal `expiryEra` bucket inside a spine block. -/
structure MortalBucketBatch where
  expiryEra : UInt64
  nftRuns : List (RunProof Digest50)
  postNftRoot : Digest50

/-- Executable distinctness check on decidable lists (`allDistinct l = true ↔ l.Nodup`). -/
def allDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

theorem allDistinct_iff_nodup {α : Type} [DecidableEq α] :
    ∀ (l : List α), allDistinct l = true ↔ l.Nodup
  | [] => by simp [allDistinct]
  | x :: xs => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons,
      allDistinct_iff_nodup xs]
    constructor
    · rintro ⟨hc, hnd⟩
      refine ⟨fun hm => ?_, hnd⟩
      have := List.contains_iff_mem.mpr hm
      rw [hc] at this
      cases this
    · rintro ⟨hnm, hnd⟩
      refine ⟨?_, hnd⟩
      cases h : xs.contains x with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp h) hnm

/-- Mortal era validity window and coarse-quantized bucket alignment guard: eternal turns (`none`)
always pass; mortal turns (`some exp`) must satisfy `0 < stride`, `curEra ≤ exp ≤ curEra + maxWindow`,
and `exp % stride == 0` so at most `maxWindow / stride + 1` buckets can be live simultaneously. -/
def mortalWindowOk (curEra maxWindow stride : UInt64) : Option UInt64 → Bool
  | none => true
  | some exp =>
    decide (0 < stride.toNat ∧
      curEra.toNat ≤ exp.toNat ∧
      exp.toNat ≤ curEra.toNat + maxWindow.toNat ∧
      exp.toNat % stride.toNat = 0)

/-- Check one authenticated intra-batch ephemeral link against the block's turns. -/
def ephemeralLinkOk (H : List UInt8 → Digest50) (turns : List TurnEnvelope)
    (l : EphemeralLink) : Bool :=
  decide (l.producerTurn < l.consumerTurn ∧ l.consumerTurn < turns.length) &&
    match turns[l.producerTurn]?, turns[l.consumerTurn]? with
    | some prod, some cons =>
      match prod.cms[l.producerOutSlot]?, cons.nfs[l.consumerInSlot]? with
      | some cmSlot, some nfSlot =>
        cmSlot == l.cm && nfSlot == l.nf &&
          l.cm == ephemeralNoteCm H l.asset l.amount l.nf l.salt
      | _, _ => false
    | _, _ => false

/-- Check all intra-batch ephemeral links: each link is causally ordered (`i < j`), slot-bound,
cryptographically authenticated, and linear (each producer output and consumer input cut at most once). -/
def ephemeralLinksOk (H : List UInt8 → Digest50) (turns : List TurnEnvelope)
    (links : List EphemeralLink) : Bool :=
  links.all (ephemeralLinkOk H turns) &&
    allDistinct (links.map fun l => (l.producerTurn, l.producerOutSlot)) &&
    allDistinct (links.map fun l => (l.consumerTurn, l.consumerInSlot))

/-- Filter out elements whose `(turnIdx, slotIdx)` appears in the cut list. -/
def filterUncutAux {α : Type} (isCut : Nat → Bool) (slot : Nat) : List α → List α
  | [] => []
  | x :: xs => if isCut slot then filterUncutAux isCut (slot + 1) xs else x :: filterUncutAux isCut (slot + 1) xs

theorem filterUncutAux_false {α : Type} :
    ∀ (slot : Nat) (xs : List α), filterUncutAux (fun _ => false) slot xs = xs
  | _, [] => rfl
  | slot, x :: xs => by simp [filterUncutAux, filterUncutAux_false (slot + 1) xs]

def isCutOutSlot (links : List EphemeralLink) (tIdx slot : Nat) : Bool :=
  links.any fun l => l.producerTurn == tIdx && l.producerOutSlot == slot

def isCutInSlot (links : List EphemeralLink) (tIdx slot : Nat) : Bool :=
  links.any fun l => l.consumerTurn == tIdx && l.consumerInSlot == slot

def indexedTurnsAux (idx : Nat) : List TurnEnvelope → List (Nat × TurnEnvelope)
  | [] => []
  | t :: ts => (idx, t) :: indexedTurnsAux (idx + 1) ts

/-- Everything a validator needs besides the state. The hashes are left abstract; theorems about
nullifier freshness return a collision of them as the alternative. -/
structure SpineParams where
  HLeaf : GapLeaf → Digest50
  HNode : Digest50 → Digest50 → Digest50
  depth : Nat
  MAX : Nat
  tctAppend : Digest50 → List Digest50 → Digest50
  verifyTurn : Digest50 → Nat → TurnEnvelope → Bool
  target : Int
  bucketWeight : EnvelopeBucket → Int
  bucketFactor : EnvelopeBucket → Nat
  den : Nat
  eraLen : Nat
  eraWindow : Nat
  /-- Maximum lifetime window `maxWindow` for mortal turns (`curEra ≤ exp ≤ curEra + maxWindow`). -/
  mortalWindowEras : UInt64 := 64
  /-- Coarse quantization stride (`> 0`) for mortal expiry buckets (`exp % mortalBucketStride == 0`). -/
  mortalBucketStride : UInt64 := 16
  /-- Genesis root of a newly initialized empty `SortedGapNft` mortal bucket (`[⟨0, MAX⟩]`). -/
  mortalGenesisRoot : Digest50 := 0#400
  /-- Hash function authenticating intra-batch ephemeral note commitments (`EPH_NOTE_V1`). -/
  HEphemeral : List UInt8 → Digest50 := fun _ => 0#400

structure SpineBlock where
  turns : List TurnEnvelope
  nftRuns : List (RunProof Digest50)
  postNftRoot : Digest50
  work : Nat
  /-- Run-grouped `SortedGapNft` batch proofs for mortal expiry buckets touched in this block. -/
  mortalBatches : List MortalBucketBatch := []
  /-- Authenticated intra-batch ephemeral note cut-elimination links. -/
  ephemeralLinks : List EphemeralLink := []

/-- The era tag every envelope of this era must carry. -/
def eraTag (s : NecessityState) : UInt8 := UInt8.ofNat (s.eraRing.era.toNat % 256)

/-- TCT anchor and fee excess pinned at the start of the current era. -/
def pinned (s : NecessityState) : Digest50 × Int64 :=
  s.eraRing.anchors.headD (s.tctRoot, s.feeExcess)

/-- The fee of an envelope: one scalar per bucket, fixed for the whole era. -/
def envelopeFee (P : SpineParams) (s : NecessityState) (t : TurnEnvelope) : Nat :=
  fakeExp (P.bucketFactor t.bucket) (pinned s).2.toInt P.den

/-- **The fee is a function of `(era, bucket)` (`envelope_fee_uniform`).** No envelope chooses
its fee, so the fee is no fingerprint and no refund note exists. -/
theorem envelope_fee_uniform (P : SpineParams) (s : NecessityState) (t₁ t₂ : TurnEnvelope)
    (hb : t₁.bucket = t₂.bucket) : envelopeFee P s t₁ = envelopeFee P s t₂ := by
  simp [envelopeFee, hb]

/-- Eternal surviving nullifiers inserted into the permanent `SortedGapNft` (mortal turns and
intra-batch cut-eliminated ephemeral inputs are excluded). -/
def blockNfs (blk : SpineBlock) : List Nat :=
  (indexedTurnsAux 0 blk.turns).flatMap fun (idx, t) =>
    match t.expiryEra with
    | none => (filterUncutAux (isCutInSlot blk.ephemeralLinks idx) 0 t.nfs.toList).map BitVec.toNat
    | some _ => []

/-- Mortal surviving nullifiers routed to bucket `exp` of `MortalNullifierRing`. -/
def mortalBucketNfs (blk : SpineBlock) (exp : UInt64) : List Nat :=
  (indexedTurnsAux 0 blk.turns).flatMap fun (idx, t) =>
    if t.expiryEra == some exp then
      (filterUncutAux (isCutInSlot blk.ephemeralLinks idx) 0 t.nfs.toList).map BitVec.toNat
    else []

/-- Surviving output commitments appended to `tctRoot` (excluding cut-eliminated ephemeral outputs). -/
def blockCms (blk : SpineBlock) : List Digest50 :=
  (indexedTurnsAux 0 blk.turns).flatMap fun (idx, t) =>
    filterUncutAux (isCutOutSlot blk.ephemeralLinks idx) 0 t.cms.toList

theorem mem_indexedTurnsAux_iff (t : TurnEnvelope) :
    ∀ (base : Nat) (ts : List TurnEnvelope),
      (∃ idx, (idx, t) ∈ indexedTurnsAux base ts) ↔ t ∈ ts
  | _, [] => by simp [indexedTurnsAux]
  | base, x :: xs => by
    simp only [indexedTurnsAux, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨idx, ⟨_, rfl⟩ | hmem⟩
      · exact Or.inl rfl
      · exact Or.inr ((mem_indexedTurnsAux_iff t (base + 1) xs).mp ⟨idx, hmem⟩)
    · rintro (rfl | hmem)
      · exact ⟨base, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨idx, hidx⟩ := (mem_indexedTurnsAux_iff t (base + 1) xs).mpr hmem
        exact ⟨idx, Or.inr hidx⟩

theorem mem_blockNfs_of_eternal_noCut {blk : SpineBlock} {t : TurnEnvelope}
    (ht : t ∈ blk.turns) (he : t.expiryEra = none) (hno : blk.ephemeralLinks = [])
    {nf : Digest50} (hnf : nf ∈ t.nfs.toList) : nf.toNat ∈ blockNfs blk := by
  unfold blockNfs
  rw [List.mem_flatMap]
  obtain ⟨idx, hidx⟩ := (mem_indexedTurnsAux_iff t 0 blk.turns).mpr ht
  refine ⟨(idx, t), hidx, ?_⟩
  dsimp only
  have hcut : isCutInSlot blk.ephemeralLinks idx = fun _ => false := by
    funext slot; simp [isCutInSlot, hno]
  rw [he, hcut, filterUncutAux_false]
  exact List.mem_map.mpr ⟨nf, hnf, rfl⟩

theorem mem_blockCms_of_noCut {blk : SpineBlock} {t : TurnEnvelope}
    (ht : t ∈ blk.turns) (hno : blk.ephemeralLinks = [])
    {cm : Digest50} (hcm : cm ∈ t.cms.toList) : cm ∈ blockCms blk := by
  unfold blockCms
  rw [List.mem_flatMap]
  obtain ⟨idx, hidx⟩ := (mem_indexedTurnsAux_iff t 0 blk.turns).mpr ht
  refine ⟨(idx, t), hidx, ?_⟩
  dsimp only
  have hcut : isCutOutSlot blk.ephemeralLinks idx = fun _ => false := by
    funext slot; simp [isCutOutSlot, hno]
  rw [hcut, filterUncutAux_false]
  exact hcm

def blockGas (P : SpineParams) (blk : SpineBlock) : Int :=
  (blk.turns.map fun t => P.bucketWeight t.bucket).sum

def turnOk (P : SpineParams) (s : NecessityState) (t : TurnEnvelope) : Bool :=
  t.wellShaped && t.eraIdx == eraTag s &&
    mortalWindowOk s.eraRing.era P.mortalWindowEras P.mortalBucketStride t.expiryEra &&
    P.verifyTurn (pinned s).1 (envelopeFee P s t) t

def nftOk (P : SpineParams) (s : NecessityState) (blk : SpineBlock) : Bool :=
  if blockNfs blk = [] then blk.postNftRoot == s.nftRoot
  else verifyBatchInsert P.HLeaf P.HNode P.MAX P.depth s.nftRoot blk.postNftRoot
    s.nftNextFree.toNat (s.nftNextFree.toNat + (blockNfs blk).length) (blockNfs blk) blk.nftRuns

/-- Pre-state `(root, nextFree)` of mortal bucket `exp` (initializing to genesis if absent). -/
def mortalBucketPre (P : SpineParams) (r : MortalRingCommit) (exp : UInt64) : Digest50 × UInt64 :=
  match r.lookup exp with
  | some b => (b.nftRoot, b.nftNextFree)
  | none => (P.mortalGenesisRoot, 1)

/-- Verify one mortal expiry bucket's `SortedGapNft` batch insertion. A batch for a bucket the
block's turns do not touch is refused: a block carries a batch for exactly the buckets it touches
(`mortalBatchOk_touches`), so it has one encoding and one post-ring. Accepting an empty batch
would upsert a genesis bucket that `panzk_zkvm::layerless_spine` never creates
(`panzk/docs/DRIFT_LEDGER.md`, S-2). -/
def mortalBatchOk (P : SpineParams) (s : NecessityState) (blk : SpineBlock)
    (mb : MortalBucketBatch) : Bool :=
  let nfs := mortalBucketNfs blk mb.expiryEra
  let (preRoot, preNext) := mortalBucketPre P s.mortalRing mb.expiryEra
  mortalWindowOk s.eraRing.era P.mortalWindowEras P.mortalBucketStride (some mb.expiryEra) &&
    decide (preNext.toNat + nfs.length < 2 ^ 64) &&
    if nfs = [] then false
    else verifyBatchInsert P.HLeaf P.HNode P.MAX P.depth preRoot mb.postNftRoot
      preNext.toNat (preNext.toNat + nfs.length) nfs mb.nftRuns

/-- **A mortal batch is for a bucket the block touches (`mortalBatchOk_touches`).** -/
theorem mortalBatchOk_touches {P : SpineParams} {s : NecessityState} {blk : SpineBlock}
    {mb : MortalBucketBatch} (h : mortalBatchOk P s blk mb = true) :
    mortalBucketNfs blk mb.expiryEra ≠ [] := by
  intro hn
  unfold mortalBatchOk at h
  simp [hn] at h

/-- Verify all mortal nullifier batches in `blk`: every touched mortal `expiryEra` has a verified
batch proof in `blk.mortalBatches` with distinct expiry eras. -/
def mortalBatchesOk (P : SpineParams) (s : NecessityState) (blk : SpineBlock) : Bool :=
  allDistinct (blk.mortalBatches.map MortalBucketBatch.expiryEra) &&
    blk.mortalBatches.all (mortalBatchOk P s blk) &&
    blk.turns.all fun t =>
      match t.expiryEra with
      | none => true
      | some exp =>
        if mortalBucketNfs blk exp = [] then true
        else blk.mortalBatches.any fun mb => mb.expiryEra == exp

/-- Apply all verified mortal bucket updates to the consensus ring commitment. -/
def applyMortalBatches (P : SpineParams) (r : MortalRingCommit) (blk : SpineBlock) :
    MortalRingCommit :=
  blk.mortalBatches.foldl (fun acc mb =>
    acc.upsert ⟨mb.expiryEra, mb.postNftRoot,
      UInt64.ofNat ((mortalBucketPre P acc mb.expiryEra).2.toNat +
        (mortalBucketNfs blk mb.expiryEra).length)⟩) r

/-- The ring lists its buckets in strictly ascending `expiryEra`. -/
def MortalRingCommit.ErasAscending (r : MortalRingCommit) : Prop :=
  r.buckets.Pairwise fun a b => a.expiryEra.toNat < b.expiryEra.toNat

theorem MortalRingCommit.mem_insertByEra (nb : MortalBucketCommit) :
    ∀ (bs : List MortalBucketCommit) (x : MortalBucketCommit),
      x ∈ MortalRingCommit.insertByEra bs nb → x = nb ∨ x ∈ bs
  | [], x, hx => by
    simp only [MortalRingCommit.insertByEra, List.mem_singleton] at hx
    exact .inl hx
  | b :: bs, x, hx => by
    unfold MortalRingCommit.insertByEra at hx
    split at hx
    · simpa using hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr List.mem_cons_self
      · rcases MortalRingCommit.mem_insertByEra nb bs x hx with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem b h)

theorem MortalRingCommit.insertByEra_ascending (nb : MortalBucketCommit) :
    ∀ (bs : List MortalBucketCommit),
      bs.Pairwise (fun a b => a.expiryEra.toNat < b.expiryEra.toNat) →
      (∀ b ∈ bs, b.expiryEra ≠ nb.expiryEra) →
      (MortalRingCommit.insertByEra bs nb).Pairwise
        (fun a b => a.expiryEra.toNat < b.expiryEra.toNat)
  | [], _, _ => List.pairwise_singleton _ _
  | b :: bs, hp, hne => by
    rw [List.pairwise_cons] at hp
    unfold MortalRingCommit.insertByEra
    split
    · rename_i hlt
      refine List.Pairwise.cons (fun x hx => ?_) (List.Pairwise.cons hp.1 hp.2)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact Nat.lt_trans hlt (hp.1 x hx)
    · rename_i hge
      have hb : b.expiryEra.toNat < nb.expiryEra.toNat := by
        have hneq : b.expiryEra.toNat ≠ nb.expiryEra.toNat := fun e =>
          hne b List.mem_cons_self (UInt64.toNat_inj.mp e)
        omega
      refine List.Pairwise.cons (fun x hx => ?_)
        (MortalRingCommit.insertByEra_ascending nb bs hp.2
          (fun y hy => hne y (List.mem_cons_of_mem b hy)))
      rcases MortalRingCommit.mem_insertByEra nb bs x hx with rfl | hx
      · exact hb
      · exact hp.1 x hx

theorem MortalRingCommit.upsert_ascending (r : MortalRingCommit) (nb : MortalBucketCommit)
    (h : r.ErasAscending) : (r.upsert nb).ErasAscending := by
  unfold MortalRingCommit.upsert
  split
  · show (r.buckets.map _).Pairwise _
    rw [List.pairwise_map]
    refine h.imp fun {a b} hab => ?_
    have hera : ∀ x : MortalBucketCommit,
        (if x.expiryEra == nb.expiryEra then nb else x).expiryEra = x.expiryEra := by
      intro x
      split
      · rename_i hx
        exact (beq_iff_eq.mp hx).symm
      · rfl
    rw [hera a, hera b]
    exact hab
  · rename_i hnone
    exact MortalRingCommit.insertByEra_ascending nb r.buckets h fun b hb e =>
      hnone (List.any_eq_true.mpr ⟨b, hb, beq_iff_eq.mpr e⟩)

theorem MortalRingCommit.evictExpired_ascending (r : MortalRingCommit) (era : UInt64)
    (h : r.ErasAscending) : (r.evictExpired era).ErasAscending :=
  h.sublist List.filter_sublist

theorem applyMortalBatches_ascending (P : SpineParams) (blk : SpineBlock) :
    ∀ r : MortalRingCommit, r.ErasAscending → (applyMortalBatches P r blk).ErasAscending := by
  unfold applyMortalBatches
  generalize blk.mortalBatches = l
  induction l with
  | nil => exact fun _ h => h
  | cons mb l ih =>
    intro r h
    exact ih _ (MortalRingCommit.upsert_ascending r _ h)

/-- New fee excess, as an integer. -/
def newExcess (P : SpineParams) (s : NecessityState) (blk : SpineBlock) : Int :=
  s.feeExcess.toInt + (blockGas P blk - P.target)

def stepOk (P : SpineParams) (s : NecessityState) (blk : SpineBlock) : Bool :=
  blk.turns.all (turnOk P s) && nftOk P s blk &&
    mortalBatchesOk P s blk &&
    ephemeralLinksOk P.HEphemeral blk.turns blk.ephemeralLinks &&
    decide (s.nftNextFree.toNat + (blockNfs blk).length < 2 ^ 64) &&
    decide (-2 ^ 63 ≤ newExcess P s blk ∧ newExcess P s blk < 2 ^ 63) &&
    decide (s.height.toNat + 1 < 2 ^ 64) &&
    decide (s.cumWork.toNat + blk.work < 2 ^ 128)

/-- Era ring after a block: a new era opens every `eraLen` blocks and pins the then-current TCT
root and fee excess. -/
def nextEraRing (P : SpineParams) (s : NecessityState) (tct' : Digest50) (ex' : Int64) : EraRing :=
  if (s.height.toNat + 1) % P.eraLen = 0 then
    { era := s.eraRing.era + 1, anchors := ((tct', ex') :: s.eraRing.anchors).take P.eraWindow }
  else s.eraRing

def post (P : SpineParams) (s : NecessityState) (blk : SpineBlock) : NecessityState :=
  let tct' := P.tctAppend s.tctRoot (blockCms blk)
  let ex' := Int64.ofInt (newExcess P s blk)
  let eraRing' := nextEraRing P s tct' ex'
  let ring' := (applyMortalBatches P s.mortalRing blk).evictExpired eraRing'.era
  { tctRoot := tct'
    nftRoot := blk.postNftRoot
    nftNextFree := UInt64.ofNat (s.nftNextFree.toNat + (blockNfs blk).length)
    eraRing := eraRing'
    feeExcess := ex'
    height := UInt64.ofNat (s.height.toNat + 1)
    cumWork := BitVec.ofNat 128 (s.cumWork.toNat + blk.work)
    weightRegistryRoot := s.weightRegistryRoot
    mortalRing := ring' }

/-- **The spine transition.** -/
def spineStep (P : SpineParams) (s : NecessityState) (blk : SpineBlock) : Option NecessityState :=
  if stepOk P s blk then some (post P s blk) else none

theorem spineStep_some {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (h : spineStep P s blk = some s') : stepOk P s blk = true ∧ s' = post P s blk := by
  unfold spineStep at h
  split at h
  · rename_i hok; exact ⟨hok, (Option.some.inj h).symm⟩
  · cases h

theorem stepOk_parts {P : SpineParams} {s : NecessityState} {blk : SpineBlock}
    (h : stepOk P s blk = true) :
    (∀ t ∈ blk.turns, turnOk P s t = true) ∧ nftOk P s blk = true ∧
      s.nftNextFree.toNat + (blockNfs blk).length < 2 ^ 64 ∧
      (-2 ^ 63 ≤ newExcess P s blk ∧ newExcess P s blk < 2 ^ 63) ∧
      s.height.toNat + 1 < 2 ^ 64 ∧ s.cumWork.toNat + blk.work < 2 ^ 128 ∧
      mortalBatchesOk P s blk = true ∧
      ephemeralLinksOk P.HEphemeral blk.turns blk.ephemeralLinks = true := by
  simp only [stepOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2,
    h.1.1.1.1.1.2, h.1.1.1.1.2⟩

/-- **Height advances by one (`spineStep_height`).** -/
theorem spineStep_height {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (h : spineStep P s blk = some s') : s'.height.toNat = s.height.toNat + 1 := by
  obtain ⟨hok, rfl⟩ := spineStep_some h
  obtain ⟨_, _, _, _, hh, _, _, _⟩ := stepOk_parts hok
  simp [post, Nat.mod_eq_of_lt hh]

/-- **Cumulative work adds the block's work (`spineStep_cumWork`).** -/
theorem spineStep_cumWork {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (h : spineStep P s blk = some s') : s'.cumWork.toNat = s.cumWork.toNat + blk.work := by
  obtain ⟨hok, rfl⟩ := spineStep_some h
  obtain ⟨_, _, _, _, _, hw, _, _⟩ := stepOk_parts hok
  simp [post, Nat.mod_eq_of_lt hw]

/-- **The mortal ring stays in ascending expiry order (`spineStep_mortalRing_ascending`).** Every
accepted step lists the ring's buckets by strictly ascending `expiryEra`, as the Rust host's
`MortalRingCommit` (built from a `BTreeMap`) does; with `mortalBatchOk_touches` the ring after a
block is the same list on both sides. -/
theorem spineStep_mortalRing_ascending {P : SpineParams} {s s' : NecessityState}
    {blk : SpineBlock} (h : spineStep P s blk = some s') (hs : s.mortalRing.ErasAscending) :
    s'.mortalRing.ErasAscending := by
  obtain ⟨_, rfl⟩ := spineStep_some h
  exact MortalRingCommit.evictExpired_ascending _ _ (applyMortalBatches_ascending P blk _ hs)

/-- **The fee excess telescopes exactly (`spineStep_excess`).** -/
theorem spineStep_excess {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (h : spineStep P s blk = some s') :
    s'.feeExcess.toInt = s.feeExcess.toInt + (blockGas P blk - P.target) := by
  obtain ⟨hok, rfl⟩ := spineStep_some h
  obtain ⟨_, _, _, ⟨h1, h2⟩, _, _, _, _⟩ := stepOk_parts hok
  exact Int64.toInt_ofInt_of_le h1 h2

/-- **Every turn is verified at its era-pinned fee (`spineStep_turns_verified`).** -/
theorem spineStep_turns_verified {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (h : spineStep P s blk = some s') (t : TurnEnvelope) (ht : t ∈ blk.turns) :
    t.wellShaped = true ∧ t.eraIdx = eraTag s ∧
      P.verifyTurn (pinned s).1 (envelopeFee P s t) t = true := by
  obtain ⟨hok, _⟩ := spineStep_some h
  have := (stepOk_parts hok).1 t ht
  simp only [turnOk, Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.2⟩

/-- **Every turn in an accepted block obeys the coarse-quantized mortal era window guard.** -/
theorem spineStep_turns_mortal_window {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (h : spineStep P s blk = some s') (t : TurnEnvelope) (ht : t ∈ blk.turns) :
    mortalWindowOk s.eraRing.era P.mortalWindowEras P.mortalBucketStride t.expiryEra = true := by
  obtain ⟨hok, _⟩ := spineStep_some h
  have := (stepOk_parts hok).1 t ht
  simp only [turnOk, Bool.and_eq_true] at this
  exact this.1.2

/-- **Expired mortal turns are unconditionally rejected by `spineStep`.** -/
theorem spineStep_expired_mortal_rejected {P : SpineParams} {s : NecessityState} {blk : SpineBlock}
    {t : TurnEnvelope} (ht : t ∈ blk.turns) {exp : UInt64} (hexp : t.expiryEra = some exp)
    (hlt : exp.toNat < s.eraRing.era.toNat) :
    spineStep P s blk = none := by
  cases h : spineStep P s blk with
  | none => rfl
  | some s' =>
    have hw := spineStep_turns_mortal_window h t ht
    rw [hexp] at hw
    simp only [mortalWindowOk, decide_eq_true_eq] at hw
    omega

/-- **Unaligned mortal turns (`exp % mortalBucketStride ≠ 0`) are unconditionally rejected by
`spineStep`.** -/
theorem spineStep_unaligned_mortal_rejected {P : SpineParams} {s : NecessityState} {blk : SpineBlock}
    {t : TurnEnvelope} (ht : t ∈ blk.turns) {exp : UInt64} (hexp : t.expiryEra = some exp)
    (hne : exp.toNat % P.mortalBucketStride.toNat ≠ 0) :
    spineStep P s blk = none := by
  cases h : spineStep P s blk with
  | none => rfl
  | some s' =>
    have hw := spineStep_turns_mortal_window h t ht
    rw [hexp] at hw
    simp only [mortalWindowOk, decide_eq_true_eq] at hw
    exact absurd hw.2.2.2 hne

/-- **Nullifier freshness or a Merkle collision (`spineStep_nf_fresh_or_collision`).** Given a
pre-state tree whose root is the state's `nftRoot` and which partitions the key domain around the
spent set, an accepted block with eternal nullifiers inserts only fresh, pairwise distinct ones, and
the post-state commits to a tree that still partitions the domain around `spent ++ blockNfs`, unless
an explicit hash collision is exhibited. -/
def spineStep_nf_fresh_or_collision {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (h : spineStep P s blk = some s') (hne : blockNfs blk ≠ [])
    (T : MTree P.depth) (spent : List Nat)
    (hroot : T.root P.HLeaf P.HNode = s.nftRoot) (hbound : s.nftNextFree.toNat ≤ 2 ^ P.depth)
    (hpart : PartitionsDomain P.MAX (T.activeLeaves s.nftNextFree.toNat) spent)
    (htail : TailEmpty T s.nftNextFree.toNat) :
    ValidFreshBatch P.HLeaf P.HNode P.MAX P.depth spent (blockNfs blk) s'.nftRoot
        s'.nftNextFree.toNat ⊕ MerkleCollision P.HLeaf P.HNode := by
  have hs := spineStep_some h
  have hparts := stepOk_parts hs.1
  have hv : verifyBatchInsert P.HLeaf P.HNode P.MAX P.depth (T.root P.HLeaf P.HNode) blk.postNftRoot
      s.nftNextFree.toNat (s.nftNextFree.toNat + (blockNfs blk).length) (blockNfs blk)
      blk.nftRuns = true := by
    have := hparts.2.1
    simp only [nftOk, hne, ↓reduceIte] at this
    rw [hroot]; exact this
  have hpostRoot : s'.nftRoot = blk.postNftRoot := by rw [hs.2]; rfl
  have hpostNext : s'.nftNextFree.toNat = s.nftNextFree.toNat + (blockNfs blk).length := by
    rw [hs.2]; simp [post, Nat.mod_eq_of_lt hparts.2.2.1]
  rw [hpostRoot, hpostNext]
  exact batch_insert_sound_or_collision P.HLeaf P.HNode P.MAX P.depth T spent _ _ _ _ _ hbound
    hpart htail hv

/-- **Mortal bucket nullifier freshness or Merkle collision (`spineStep_mortal_fresh_or_collision`).**
For any mortal bucket batch `mb ∈ blk.mortalBatches` with non-empty nullifiers, accepted `spineStep`
either certifies a fresh `SortedGapNft` batch in bucket `mb.expiryEra` or exhibits a Merkle collision. -/
def spineStep_mortal_fresh_or_collision {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (h : spineStep P s blk = some s') {mb : MortalBucketBatch} (hmb : mb ∈ blk.mortalBatches)
    (hne : mortalBucketNfs blk mb.expiryEra ≠ [])
    (T : MTree P.depth) (spent : List Nat)
    (hroot : T.root P.HLeaf P.HNode = (mortalBucketPre P s.mortalRing mb.expiryEra).1)
    (hbound : (mortalBucketPre P s.mortalRing mb.expiryEra).2.toNat ≤ 2 ^ P.depth)
    (hpart : PartitionsDomain P.MAX
      (T.activeLeaves (mortalBucketPre P s.mortalRing mb.expiryEra).2.toNat) spent)
    (htail : TailEmpty T (mortalBucketPre P s.mortalRing mb.expiryEra).2.toNat) :
    ValidFreshBatch P.HLeaf P.HNode P.MAX P.depth spent (mortalBucketNfs blk mb.expiryEra)
        mb.postNftRoot
        ((mortalBucketPre P s.mortalRing mb.expiryEra).2.toNat +
          (mortalBucketNfs blk mb.expiryEra).length) ⊕
      MerkleCollision P.HLeaf P.HNode := by
  have hs := spineStep_some h
  have hparts := stepOk_parts hs.1
  have hmbOk : mortalBatchOk P s blk mb = true := by
    have hm := hparts.2.2.2.2.2.2.1
    simp only [mortalBatchesOk, Bool.and_eq_true, List.all_eq_true] at hm
    exact hm.1.2 mb hmb
  have hv : verifyBatchInsert P.HLeaf P.HNode P.MAX P.depth (T.root P.HLeaf P.HNode) mb.postNftRoot
      (mortalBucketPre P s.mortalRing mb.expiryEra).2.toNat
      ((mortalBucketPre P s.mortalRing mb.expiryEra).2.toNat +
        (mortalBucketNfs blk mb.expiryEra).length)
      (mortalBucketNfs blk mb.expiryEra) mb.nftRuns = true := by
    unfold mortalBatchOk at hmbOk
    simp only [Bool.and_eq_true, hne, ↓reduceIte] at hmbOk
    rw [hroot]
    exact hmbOk.2
  exact batch_insert_sound_or_collision P.HLeaf P.HNode P.MAX P.depth T spent _ _ _ _ _ hbound
    hpart htail hv

/-- Run a list of blocks. -/
def runSpine (P : SpineParams) : NecessityState → List SpineBlock → Option NecessityState
  | s, [] => some s
  | s, b :: bs => match spineStep P s b with
    | some s' => runSpine P s' bs
    | none => none

/-- **Excess over a whole history (`runSpine_excess`).** -/
theorem runSpine_excess (P : SpineParams) : ∀ (s s' : NecessityState) (bs : List SpineBlock),
    runSpine P s bs = some s' →
      s'.feeExcess.toInt = excessAfter s.feeExcess.toInt P.target (bs.map (blockGas P))
  | s, s', [], h => by
    simp only [runSpine, Option.some.injEq] at h; subst h; rfl
  | s, s', b :: bs, h => by
    simp only [runSpine] at h
    split at h
    · rename_i s1 h1
      rw [runSpine_excess P s1 s' bs h, spineStep_excess h1]
      rfl
    · cases h

/-! ## 6. `ERA`-Windowed Evictable `MortalNullifierRing` (Zero Permanent Bytes After Expiry) -/

/-- One expiry-bucketed mortal nullifier set backed by a `SortedGapNft` leaf partition. -/
structure MortalBucket where
  expiryEra : UInt64
  leaves : List GapLeaf
  spent : List Nat
  deriving DecidableEq, Repr

/-- Genesis `SortedGapNft` bucket `[⟨0, MAX⟩]` with empty spent set. -/
def MortalBucket.genesis (exp : UInt64) (MAX : Nat) : MortalBucket :=
  ⟨exp, [⟨0, MAX⟩], []⟩

/-- Storage footprint of one bucket in bytes (`100` bytes per `GapLeaf`, two 50-byte `Digest50`s). -/
def MortalBucket.byteSize (b : MortalBucket) : Nat :=
  b.leaves.length * 100

/-- Executable checked run-grouped insertion matching `PanZk.Zkvm.SortedGapNft.applyRunGroupedBatch`. -/
def applyRunsChecked (leaves : List GapLeaf) : List GapRun → Option (List GapLeaf)
  | [] => some leaves
  | r :: rs =>
    match leaves[r.slot]? with
    | none => none
    | some g =>
      if checkChainStrict g.lo g.hi r.nfs then
        applyRunsChecked (applyRun leaves r) rs
      else none

theorem applyRunsChecked_sound :
    ∀ (leaves leaves' : List GapLeaf) (runs : List GapRun),
      applyRunsChecked leaves runs = some leaves' →
      ValidRunBatch leaves runs ∧ leaves' = applyRunGroupedBatch leaves runs
  | leaves, leaves', [], h => by
    simp only [applyRunsChecked, Option.some.injEq] at h
    exact ⟨ValidRunBatch.nil leaves, h.symm⟩
  | leaves, leaves', r :: rs, h => by
    unfold applyRunsChecked at h
    cases hget : leaves[r.slot]? with
    | none => simp [hget] at h
    | some g =>
      simp only [hget] at h
      split at h
      · rename_i hchain
        have hlt : r.slot < leaves.length := by
          cases Decidable.em (r.slot < leaves.length) with
          | inl hl => exact hl
          | inr hnl =>
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hnl)] at hget
            cases hget
        have hElem : leaves[r.slot] = g := by
          rw [List.getElem?_eq_getElem hlt] at hget
          exact Option.some.inj hget
        have hValidRun : ValidRunOn leaves r :=
          ⟨hlt, hElem ▸ checkChainStrict_sound hchain⟩
        obtain ⟨hRest, hEq⟩ := applyRunsChecked_sound (applyRun leaves r) leaves' rs h
        exact ⟨ValidRunBatch.cons leaves r rs hValidRun hRest, hEq⟩
      · cases h

/-- Full-node `ERA`-windowed ring of coarse-quantized mortal sorted-gap nullifier buckets.
Every live bucket satisfies `currentEra ≤ expiryEra ≤ currentEra + maxWindow` and
`expiryEra % bucketStride = 0`. -/
structure MortalNullifierRing where
  currentEra : UInt64
  maxWindow : UInt64
  MAX : Nat
  buckets : List MortalBucket
  bucketStride : UInt64 := 16
  deriving DecidableEq, Repr

/-- Empty ring initialized at `startEra` with bounded window `maxWindow`, coarse bucket stride
`bucketStride` (default `16`), and key domain `(0, MAX)`. -/
def MortalNullifierRing.empty (startEra maxWindow : UInt64) (MAX : Nat)
    (bucketStride : UInt64 := 16) : MortalNullifierRing :=
  ⟨startEra, maxWindow, MAX, [], bucketStride⟩

/-- Validity-window and coarse-alignment guard `0 < bucketStride ∧ currentEra ≤ exp ≤ currentEra + maxWindow ∧ exp % bucketStride = 0`. -/
def MortalNullifierRing.windowValid (ring : MortalNullifierRing) (exp : UInt64) : Bool :=
  mortalWindowOk ring.currentEra ring.maxWindow ring.bucketStride (some exp)

/-- Look up the bucket for `exp`, if present. -/
def MortalNullifierRing.getBucket (ring : MortalNullifierRing) (exp : UInt64) :
    Option MortalBucket :=
  ring.buckets.find? fun b => b.expiryEra == exp

/-- Upsert one bucket by `expiryEra`, preserving distinctness of bucket expiry eras. -/
def upsertMortalBucket : List MortalBucket → MortalBucket → List MortalBucket
  | [], nb => [nb]
  | b :: bs, nb =>
    if b.expiryEra == nb.expiryEra then nb :: bs
    else b :: upsertMortalBucket bs nb

/-- Total bytes retained in `ring` for a specific expiry era `exp`. -/
def MortalNullifierRing.bytesForExpiry (ring : MortalNullifierRing) (exp : UInt64) : Nat :=
  ((ring.buckets.filter fun b => b.expiryEra == exp).map MortalBucket.byteSize).sum

/-- Total bytes retained in `ring` across all expired buckets (`expiryEra < currentEra`). -/
def MortalNullifierRing.expiredBytes (ring : MortalNullifierRing) : Nat :=
  ((ring.buckets.filter fun b => decide (b.expiryEra.toNat < ring.currentEra.toNat)).map
    MortalBucket.byteSize).sum

/-- Check and insert a run-grouped mortal nullifier batch into bucket `exp`. -/
def MortalNullifierRing.insertMortal (ring : MortalNullifierRing) (exp : UInt64)
    (runs : List GapRun) : Option MortalNullifierRing :=
  if ring.windowValid exp && !runs.isEmpty then
    let cur := (ring.getBucket exp).getD (MortalBucket.genesis exp ring.MAX)
    match applyRunsChecked cur.leaves runs with
    | none => none
    | some leaves' =>
      let nb : MortalBucket := ⟨exp, leaves', cur.spent ++ batchNullifiers runs⟩
      some { ring with buckets := upsertMortalBucket ring.buckets nb }
  else none

/-- Advance the ring's era monotonically (`currentEra ≤ newEra`) and evict EVERY bucket with
`expiryEra < newEra` down to `0` permanent bytes. -/
def MortalNullifierRing.advanceEra (ring : MortalNullifierRing) (newEra : UInt64) :
    Option MortalNullifierRing :=
  if ring.currentEra.toNat ≤ newEra.toNat then
    some { ring with
      currentEra := newEra
      buckets := ring.buckets.filter fun b => decide (newEra.toNat ≤ b.expiryEra.toNat) }
  else none

/-- Operations executable on a `MortalNullifierRing` over time. -/
inductive MortalRingOp where
  | insert (exp : UInt64) (runs : List GapRun)
  | advanceEra (newEra : UInt64)
  deriving DecidableEq, Repr

/-- Execute one ring operation. -/
def MortalNullifierRing.step (ring : MortalNullifierRing) : MortalRingOp → Option MortalNullifierRing
  | .insert exp runs => ring.insertMortal exp runs
  | .advanceEra newEra => ring.advanceEra newEra

/-- Execute a trace of interleaved mortal inserts and monotonic era advancements. -/
def runMortalRing : MortalNullifierRing → List MortalRingOp → Option MortalNullifierRing
  | r, [] => some r
  | r, op :: ops =>
    match r.step op with
    | some r' => runMortalRing r' ops
    | none => none

/-- Structural invariant of `MortalNullifierRing`:
1. Domain `0 < MAX` and coarse bucket stride `0 < bucketStride`;
2. At most one bucket per `expiryEra`;
3. Every retained bucket is live (`currentEra ≤ expiryEra ≤ currentEra + maxWindow`);
4. Every retained bucket is coarse-aligned (`expiryEra % bucketStride = 0`);
5. Every bucket satisfies `SortedGapNft.PartitionsDomain MAX b.leaves b.spent`. -/
structure MortalRingInv (ring : MortalNullifierRing) : Prop where
  hMax : 0 < ring.MAX
  hStridePos : 0 < ring.bucketStride.toNat
  nodupEras : (ring.buckets.map MortalBucket.expiryEra).Nodup
  allLive : ∀ b ∈ ring.buckets, ring.currentEra.toNat ≤ b.expiryEra.toNat
  allInWindow : ∀ b ∈ ring.buckets, b.expiryEra.toNat ≤ ring.currentEra.toNat + ring.maxWindow.toNat
  allAligned : ∀ b ∈ ring.buckets, b.expiryEra.toNat % ring.bucketStride.toNat = 0
  allPartition : ∀ b ∈ ring.buckets, PartitionsDomain ring.MAX b.leaves b.spent

theorem mortalRing_empty_inv (startEra maxWindow : UInt64) (MAX : Nat) (hMax : 0 < MAX)
    (bucketStride : UInt64 := 16) (hStride : 0 < bucketStride.toNat := by decide) :
    MortalRingInv (MortalNullifierRing.empty startEra maxWindow MAX bucketStride) where
  hMax := hMax
  hStridePos := hStride
  nodupEras := List.nodup_nil
  allLive := fun _ h => nomatch h
  allInWindow := fun _ h => nomatch h
  allAligned := fun _ h => nomatch h
  allPartition := fun _ h => nomatch h

private theorem upsertMortalBucket_mem_self (nb : MortalBucket) :
    ∀ bs, nb ∈ upsertMortalBucket bs nb
  | [] => List.mem_cons_self
  | b :: bs => by
    unfold upsertMortalBucket
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (upsertMortalBucket_mem_self nb bs)

private theorem upsertMortalBucket_mem_other (nb : MortalBucket) :
    ∀ bs (x : MortalBucket), x ∈ bs → x.expiryEra ≠ nb.expiryEra → x ∈ upsertMortalBucket bs nb
  | [], _, hx, _ => nomatch hx
  | b :: bs, x, hx, hne => by
    unfold upsertMortalBucket
    rcases List.mem_cons.mp hx with rfl | htail
    · have hf : (x.expiryEra == nb.expiryEra) = false := beq_false_of_ne hne
      simp [hf]
    · split
      · rename_i heq
        have hb : b.expiryEra = nb.expiryEra := beq_iff_eq.mp heq
        exact List.mem_cons_of_mem _ htail
      · exact List.mem_cons_of_mem _ (upsertMortalBucket_mem_other nb bs x htail hne)

private theorem upsertMortalBucket_mem_cases (nb : MortalBucket) :
    ∀ bs (x : MortalBucket), x ∈ upsertMortalBucket bs nb → x = nb ∨ x ∈ bs
  | [], x, hx => by
    simp only [upsertMortalBucket, List.mem_singleton] at hx
    exact Or.inl hx
  | b :: bs, x, hx => by
    unfold upsertMortalBucket at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ htail)
    · rcases List.mem_cons.mp hx with rfl | htail
      · exact Or.inr List.mem_cons_self
      · rcases upsertMortalBucket_mem_cases nb bs x htail with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hm)

private theorem upsertMortalBucket_nodup (nb : MortalBucket) :
    ∀ bs, (bs.map MortalBucket.expiryEra).Nodup →
      ((upsertMortalBucket bs nb).map MortalBucket.expiryEra).Nodup
  | [], _ => by simp [upsertMortalBucket]
  | b :: bs, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold upsertMortalBucket
    split
    · rename_i heq
      have hb : b.expiryEra = nb.expiryEra := beq_iff_eq.mp heq
      simp only [List.map_cons, List.nodup_cons]
      exact ⟨hb ▸ hnd.1, hnd.2⟩
    · rename_i hne
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, upsertMortalBucket_nodup nb bs hnd.2⟩
      intro hmem
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
      rcases upsertMortalBucket_mem_cases nb bs x hx with rfl | hm
      · exact hne (beq_iff_eq.mpr hxe.symm)
      · exact hnd.1 (List.mem_map.mpr ⟨x, hm, hxe⟩)

private theorem find_bucket_unique {bs : List MortalBucket}
    (hnd : (bs.map MortalBucket.expiryEra).Nodup)
    {b₁ b₂ : MortalBucket} (h₁ : b₁ ∈ bs) (h₂ : b₂ ∈ bs)
    (heq : b₁.expiryEra = b₂.expiryEra) : b₁ = b₂ := by
  induction bs with
  | nil => cases h₁
  | cons b bs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with rfl | hm₁ <;> rcases List.mem_cons.mp h₂ with rfl | hm₂
    · rfl
    · exfalso; exact hnd.1 (List.mem_map.mpr ⟨b₂, hm₂, heq.symm⟩)
    · exfalso; exact hnd.1 (List.mem_map.mpr ⟨b₁, hm₁, heq⟩)
    · exact ih hnd.2 hm₁ hm₂

private theorem getBucket_eq_some_of_mem {ring : MortalNullifierRing}
    (hInv : MortalRingInv ring) {b : MortalBucket} (hb : b ∈ ring.buckets) :
    ring.getBucket b.expiryEra = some b := by
  unfold MortalNullifierRing.getBucket
  cases hf : ring.buckets.find? (fun x => x.expiryEra == b.expiryEra) with
  | none =>
    have hall := List.find?_eq_none.mp hf b hb
    simp at hall
  | some b' =>
    have hm := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have heq : b'.expiryEra = b.expiryEra := beq_iff_eq.mp hpred
    rw [find_bucket_unique hInv.nodupEras hm hb heq]

theorem insertMortal_preserves_inv {ring ring' : MortalNullifierRing} {exp : UInt64}
    {runs : List GapRun} (hInv : MortalRingInv ring)
    (hStep : ring.insertMortal exp runs = some ring') :
    MortalRingInv ring' ∧
      ring'.currentEra = ring.currentEra ∧
      (∃ b ∈ ring'.buckets, b.expiryEra = exp ∧
        (∀ nf ∈ batchNullifiers runs, nf ∈ b.spent) ∧
        (∀ bOld ∈ ring.buckets, bOld.expiryEra = exp → ∀ nf ∈ bOld.spent, nf ∈ b.spent)) ∧
      (∀ bOld ∈ ring.buckets, bOld.expiryEra ≠ exp → bOld ∈ ring'.buckets) := by
  unfold MortalNullifierRing.insertMortal at hStep
  split at hStep
  · rename_i hCond
    simp only [Bool.and_eq_true, MortalNullifierRing.windowValid, mortalWindowOk,
      decide_eq_true_eq] at hCond
    let cur := (ring.getBucket exp).getD (MortalBucket.genesis exp ring.MAX)
    have hCurPart : PartitionsDomain ring.MAX cur.leaves cur.spent := by
      change PartitionsDomain ring.MAX
        ((ring.getBucket exp).getD (MortalBucket.genesis exp ring.MAX)).leaves
        ((ring.getBucket exp).getD (MortalBucket.genesis exp ring.MAX)).spent
      cases hg : ring.getBucket exp with
      | none => exact genesis_partitions_domain hInv.hMax
      | some b => exact hInv.allPartition b (List.mem_of_find?_eq_some hg)
    cases hApp : applyRunsChecked cur.leaves runs with
    | none => simp [cur, hApp] at hStep
    | some leaves' =>
      simp only [cur, hApp, Option.some.injEq] at hStep
      subst hStep
      obtain ⟨hBatch, rfl⟩ := applyRunsChecked_sound cur.leaves leaves' runs hApp
      have hPostPart := (batch_insert_preserves_partition hCurPart hBatch).1
      let nb : MortalBucket := ⟨exp, applyRunGroupedBatch cur.leaves runs, cur.spent ++ batchNullifiers runs⟩
      have hInv' : MortalRingInv { ring with buckets := upsertMortalBucket ring.buckets nb } :=
        { hMax := hInv.hMax
          hStridePos := hInv.hStridePos
          nodupEras := upsertMortalBucket_nodup nb ring.buckets hInv.nodupEras
          allLive := fun x hx => by
            rcases upsertMortalBucket_mem_cases nb ring.buckets x hx with rfl | hm
            · exact hCond.1.2.1
            · exact hInv.allLive x hm
          allInWindow := fun x hx => by
            rcases upsertMortalBucket_mem_cases nb ring.buckets x hx with rfl | hm
            · exact hCond.1.2.2.1
            · exact hInv.allInWindow x hm
          allAligned := fun x hx => by
            rcases upsertMortalBucket_mem_cases nb ring.buckets x hx with rfl | hm
            · exact hCond.1.2.2.2
            · exact hInv.allAligned x hm
          allPartition := fun x hx => by
            rcases upsertMortalBucket_mem_cases nb ring.buckets x hx with rfl | hm
            · exact hPostPart
            · exact hInv.allPartition x hm }
      refine ⟨hInv', rfl, ?_, ?_⟩
      · refine ⟨nb, upsertMortalBucket_mem_self nb ring.buckets, rfl,
          fun nf hnf => List.mem_append_right _ hnf, fun bOld hbOld heq nf hnf => ?_⟩
        have hFind : ring.getBucket exp = some bOld := by
          rw [← heq]; exact getBucket_eq_some_of_mem hInv hbOld
        have hCurEq : cur = bOld := by simp [cur, hFind]
        exact List.mem_append_left _ (hCurEq ▸ hnf)
      · intro bOld hbOld hne
        exact upsertMortalBucket_mem_other nb ring.buckets bOld hbOld hne
  · cases hStep

private theorem nodup_map_filter {α β : Type} (f : α → β) (p : α → Bool) :
    ∀ (l : List α), (l.map f).Nodup → ((l.filter p).map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_filter f p xs hnd.2⟩
      intro hmem
      obtain ⟨y, hy, hyf⟩ := List.mem_map.mp hmem
      exact hnd.1 (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hyf⟩)
    · exact nodup_map_filter f p xs hnd.2

private theorem sum_map_eq_zero_of_filter_empty {α : Type} (f : α → Nat) (l : List α)
    (h : l = []) : (l.map f).sum = 0 := by
  subst h; rfl

theorem advanceEra_preserves_inv {ring ring' : MortalNullifierRing} {newEra : UInt64}
    (hInv : MortalRingInv ring) (hAdv : ring.advanceEra newEra = some ring') :
    MortalRingInv ring' ∧
      ring.currentEra.toNat ≤ newEra.toNat ∧
      ring'.currentEra = newEra ∧
      ring'.expiredBytes = 0 ∧
      (∀ exp : UInt64, exp.toNat < newEra.toNat → ring'.bytesForExpiry exp = 0) ∧
      (∀ b ∈ ring.buckets, newEra.toNat ≤ b.expiryEra.toNat → b ∈ ring'.buckets) := by
  unfold MortalNullifierRing.advanceEra at hAdv
  split at hAdv
  · rename_i hle
    simp only [Option.some.injEq] at hAdv
    subst hAdv
    have hInv' : MortalRingInv { ring with
        currentEra := newEra
        buckets := ring.buckets.filter fun b => decide (newEra.toNat ≤ b.expiryEra.toNat) } :=
      { hMax := hInv.hMax
        hStridePos := hInv.hStridePos
        nodupEras := nodup_map_filter MortalBucket.expiryEra _ ring.buckets hInv.nodupEras
        allLive := fun b hb => by
          have := (List.mem_filter.mp hb).2
          simpa using this
        allInWindow := fun b hb => by
          have hOld := hInv.allInWindow b (List.mem_filter.mp hb).1
          simp only []
          omega
        allAligned := fun b hb => hInv.allAligned b (List.mem_filter.mp hb).1
        allPartition := fun b hb => hInv.allPartition b (List.mem_filter.mp hb).1 }
    have hExpEmpty :
        (ring.buckets.filter (fun b => decide (newEra.toNat ≤ b.expiryEra.toNat))).filter
          (fun b => decide (b.expiryEra.toNat < newEra.toNat)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      have hlive : newEra.toNat ≤ b.expiryEra.toNat := by simpa using (List.mem_filter.mp hb).2
      simp only [decide_eq_true_eq]; omega
    refine ⟨hInv', hle, rfl, ?_, ?_, ?_⟩
    · unfold MortalNullifierRing.expiredBytes
      exact sum_map_eq_zero_of_filter_empty _ _ hExpEmpty
    · intro exp hlt
      unfold MortalNullifierRing.bytesForExpiry
      apply sum_map_eq_zero_of_filter_empty
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      have hlive : newEra.toNat ≤ b.expiryEra.toNat := by simpa using (List.mem_filter.mp hb).2
      simp only [beq_iff_eq]
      intro heq
      rw [heq] at hlive
      omega
    · intro b hb hlive
      exact List.mem_filter.mpr ⟨hb, decide_eq_true hlive⟩
  · cases hAdv

private theorem runMortalRing_preserves_bucket_while_live :
    ∀ (ops : List MortalRingOp) (r₁ r₂ : MortalNullifierRing),
      MortalRingInv r₁ →
      runMortalRing r₁ ops = some r₂ →
      MortalRingInv r₂ ∧
        r₁.currentEra.toNat ≤ r₂.currentEra.toNat ∧
        ∀ (exp : UInt64) (nf : Nat),
          r₂.currentEra.toNat ≤ exp.toNat →
          (∃ b₁ ∈ r₁.buckets, b₁.expiryEra = exp ∧ nf ∈ b₁.spent) →
          ∃ b₂ ∈ r₂.buckets, b₂.expiryEra = exp ∧ nf ∈ b₂.spent
  | [], r₁, r₂, hInv, hRun => by
    simp only [runMortalRing, Option.some.injEq] at hRun
    subst hRun
    exact ⟨hInv, Nat.le_refl _, fun _ _ _ h => h⟩
  | op :: ops, r₁, r₂, hInv, hRun => by
    simp only [runMortalRing] at hRun
    cases hStep : r₁.step op with
    | none => simp [hStep] at hRun
    | some rm =>
      simp only [hStep] at hRun
      cases op with
      | insert expOp runs =>
        obtain ⟨hInvM, hEraM, ⟨bNew, hbNew, hExpNew, _, hCarry⟩, hOthers⟩ :=
          insertMortal_preserves_inv hInv hStep
        obtain ⟨hInv2, hEra2, hKeep2⟩ := runMortalRing_preserves_bucket_while_live ops rm r₂ hInvM hRun
        refine ⟨hInv2, hEraM ▸ hEra2, fun exp nf hLive ⟨b₁, hb₁, hExp₁, hNf₁⟩ => ?_⟩
        apply hKeep2 exp nf hLive
        by_cases he : exp = expOp
        · subst he
          exact ⟨bNew, hbNew, hExpNew, hCarry b₁ hb₁ hExp₁ nf hNf₁⟩
        · exact ⟨b₁, hOthers b₁ hb₁ (hExp₁ ▸ he), hExp₁, hNf₁⟩
      | advanceEra newEra =>
        obtain ⟨hInvM, hLeM, hEraM, _, _, hRetain⟩ := advanceEra_preserves_inv hInv hStep
        obtain ⟨hInv2, hEra2, hKeep2⟩ := runMortalRing_preserves_bucket_while_live ops rm r₂ hInvM hRun
        have hRmEra : rm.currentEra.toNat = newEra.toNat := congrArg UInt64.toNat hEraM
        refine ⟨hInv2, by omega, fun exp nf hLive ⟨b₁, hb₁, hExp₁, hNf₁⟩ => ?_⟩
        apply hKeep2 exp nf hLive
        have hB1Exp : b₁.expiryEra.toNat = exp.toNat := congrArg UInt64.toNat hExp₁
        have hNewLe : newEra.toNat ≤ b₁.expiryEra.toNat := by omega
        exact ⟨b₁, hRetain b₁ hb₁ hNewLe, hExp₁, hNf₁⟩

/-- **Theorem 1 (`mortal_nf_no_double_spend_while_live`):**
Once a mortal nullifier `nf` has been accepted into bucket `exp` of a `MortalNullifierRing`,
across ANY sequence of subsequent interleaved inserts and monotonic era advancements `ops`
reaching any state `r₂` still within `exp`'s live window (`r₂.currentEra ≤ exp`), NO batch
containing `nf` can be accepted into bucket `exp` again (`r₂.insertMortal exp runs₂ = none`)! -/
theorem mortal_nf_no_double_spend_while_live
    {r₀ r₁ r₂ : MortalNullifierRing} {exp : UInt64} {runs₁ runs₂ : List GapRun}
    {ops : List MortalRingOp} {nf : Nat}
    (hInv : MortalRingInv r₀)
    (hIns₁ : r₀.insertMortal exp runs₁ = some r₁)
    (hNf₁ : nf ∈ batchNullifiers runs₁)
    (hRun : runMortalRing r₁ ops = some r₂)
    (hLive : r₂.currentEra.toNat ≤ exp.toNat)
    (hNf₂ : nf ∈ batchNullifiers runs₂) :
    r₂.insertMortal exp runs₂ = none := by
  obtain ⟨hInv₁, _, ⟨b₁, hb₁, hExp₁, hMem₁, _⟩, _⟩ := insertMortal_preserves_inv hInv hIns₁
  obtain ⟨hInv₂, _, hKeep⟩ := runMortalRing_preserves_bucket_while_live ops r₁ r₂ hInv₁ hRun
  obtain ⟨b₂, hb₂, hExp₂, hMem₂⟩ := hKeep exp nf hLive ⟨b₁, hb₁, hExp₁, hMem₁ nf hNf₁⟩
  cases hIns₂ : r₂.insertMortal exp runs₂ with
  | none => rfl
  | some r₃ =>
    unfold MortalNullifierRing.insertMortal at hIns₂
    split at hIns₂
    · have hGet : r₂.getBucket exp = some b₂ := by
        rw [← hExp₂]; exact getBucket_eq_some_of_mem hInv₂ hb₂
      simp only [hGet, Option.getD_some] at hIns₂
      cases hApp : applyRunsChecked b₂.leaves runs₂ with
      | none => simp [hApp] at hIns₂
      | some leaves' =>
        obtain ⟨hBatch, _⟩ := applyRunsChecked_sound b₂.leaves leaves' runs₂ hApp
        have hFresh := (batch_insert_preserves_partition (hInv₂.allPartition b₂ hb₂) hBatch).2.1 nf hNf₂
        exact absurd hMem₂ hFresh.2.2
    · cases hIns₂

/-- **Theorem 2 (`evicted_mortal_nf_unreplayable`):**
Once `advanceEra` moves the ring to `newEra` with `exp < newEra`:
1. Bucket `exp` is evicted to **`0` permanent bytes** (`r₁.bytesForExpiry exp = 0` and
   `r₁.expiredBytes = 0`);
2. At `r₁` and at EVERY future reachable state `r₂` (`runMortalRing r₁ ops = some r₂`), any attempt
   to replay ANY batch into bucket `exp` is unconditionally rejected by the era window guard
   (`r₂.insertMortal exp runs = none`), proving eviction to `0` bytes is 100% sound! -/
theorem evicted_mortal_nf_unreplayable
    {r₀ r₁ r₂ : MortalNullifierRing} {newEra exp : UInt64} {ops : List MortalRingOp}
    {runs : List GapRun}
    (hInv : MortalRingInv r₀)
    (hAdv : r₀.advanceEra newEra = some r₁)
    (hExp : exp.toNat < newEra.toNat)
    (hRun : runMortalRing r₁ ops = some r₂) :
    r₁.bytesForExpiry exp = 0 ∧
      r₁.expiredBytes = 0 ∧
      r₂.insertMortal exp runs = none := by
  obtain ⟨hInv₁, _, hEra₁, hExpZero, hBytesZero, _⟩ := advanceEra_preserves_inv hInv hAdv
  obtain ⟨_, hMono, _⟩ := runMortalRing_preserves_bucket_while_live ops r₁ r₂ hInv₁ hRun
  have hR1Era : r₁.currentEra.toNat = newEra.toNat := congrArg UInt64.toNat hEra₁
  refine ⟨hBytesZero exp hExp, hExpZero, ?_⟩
  unfold MortalNullifierRing.insertMortal MortalNullifierRing.windowValid mortalWindowOk
  have hGt : ¬ (0 < r₂.bucketStride.toNat ∧
      r₂.currentEra.toNat ≤ exp.toNat ∧
      exp.toNat ≤ r₂.currentEra.toNat + r₂.maxWindow.toNat ∧
      exp.toNat % r₂.bucketStride.toNat = 0) := by omega
  simp [hGt]

/-- **Global Mortal Replay Impossibility (`mortal_nf_globally_unreplayable`):**
Combining `mortal_nf_no_double_spend_while_live` and `evicted_mortal_nf_unreplayable`: once `nf` is
accepted into bucket `exp`, NO later state `r₂` in ANY trace (whether before or after eviction!)
can EVER accept `nf` into bucket `exp` again. -/
theorem mortal_nf_globally_unreplayable
    {r₀ r₁ r₂ : MortalNullifierRing} {exp : UInt64} {runs₁ runs₂ : List GapRun}
    {ops : List MortalRingOp} {nf : Nat}
    (hInv : MortalRingInv r₀)
    (hIns₁ : r₀.insertMortal exp runs₁ = some r₁)
    (hNf₁ : nf ∈ batchNullifiers runs₁)
    (hRun : runMortalRing r₁ ops = some r₂)
    (hNf₂ : nf ∈ batchNullifiers runs₂) :
    r₂.insertMortal exp runs₂ = none := by
  by_cases hLive : r₂.currentEra.toNat ≤ exp.toNat
  · exact mortal_nf_no_double_spend_while_live hInv hIns₁ hNf₁ hRun hLive hNf₂
  · unfold MortalNullifierRing.insertMortal MortalNullifierRing.windowValid mortalWindowOk
    have hNeg : ¬ (0 < r₂.bucketStride.toNat ∧
        r₂.currentEra.toNat ≤ exp.toNat ∧
        exp.toNat ≤ r₂.currentEra.toNat + r₂.maxWindow.toNat ∧
        exp.toNat % r₂.bucketStride.toNat = 0) := by omega
    simp [hNeg]

private theorem erase_length_of_mem {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α), x ∈ l → (l.erase x).length + 1 = l.length
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    simp only [List.erase_cons]
    cases hxy : (y == x)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · simp at hxy
      · have ih := erase_length_of_mem ys x hmem
        omega
    · simp only [↓reduceIte, List.length_cons]

private theorem mem_erase_of_ne {α : Type} [DecidableEq α] :
    ∀ (l : List α) {x y : α}, y ∈ l → y ≠ x → y ∈ l.erase x
  | [], _, _, h, _ => nomatch h
  | z :: zs, x, y, h, hne => by
    simp only [List.erase_cons]
    cases hzx : (z == x)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (mem_erase_of_ne zs hmem hne)
    · simp only [↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd (beq_iff_eq.mp hzx) hne
      · exact hmem

private theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    simp only [List.nodup_cons] at hnd
    have hx : x ∈ ys := hsub x List.mem_cons_self
    have hsub' : ∀ y ∈ xs, y ∈ ys.erase x := fun y hy =>
      mem_erase_of_ne ys (hsub y (List.mem_cons_of_mem _ hy)) (fun he => hnd.1 (he ▸ hy))
    have ih := nodup_length_le xs (ys.erase x) hnd.2 hsub'
    have hel := erase_length_of_mem ys x hx
    simp only [List.length_cons]
    omega

private theorem nodup_map_of_injOn {α β : Type} (f : α → β) :
    ∀ (xs : List α), xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_injOn f xs hnd.2 (fun a ha b hb =>
      hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    have heq := hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hfy
    exact hnd.1 (heq ▸ hy)

/-- Any duplicate-free list of stride-aligned expiry eras inside `[curEra, curEra + maxWindow]`
has cardinality at most `maxWindow / stride + 1`. -/
theorem aligned_buckets_length_le (curEra maxWindow stride : Nat) (hStride : 0 < stride)
    (eras : List UInt64) (hnd : eras.Nodup)
    (hWin : ∀ e ∈ eras, curEra ≤ e.toNat ∧ e.toNat ≤ curEra + maxWindow ∧ e.toNat % stride = 0) :
    eras.length ≤ maxWindow / stride + 1 := by
  let lo := (curEra + stride - 1) / stride
  let idx : UInt64 → Nat := fun e => e.toNat / stride - lo
  have hLoGe : curEra ≤ lo * stride := by
    have hdm := Nat.div_add_mod (curEra + stride - 1) stride
    have hmod := Nat.mod_lt (curEra + stride - 1) hStride
    have hcomm : stride * ((curEra + stride - 1) / stride) = lo * stride := Nat.mul_comm _ _
    omega
  have hIdxLt : ∀ e ∈ eras, idx e < maxWindow / stride + 1 := by
    intro e he
    obtain ⟨hGe, hLe, hMod⟩ := hWin e he
    have heMul : e.toNat = (e.toNat / stride) * stride := by
      have hdm := Nat.div_add_mod e.toNat stride
      have hcomm : stride * (e.toNat / stride) = (e.toNat / stride) * stride := Nat.mul_comm _ _
      omega
    have hLoLe : lo ≤ e.toNat / stride := by
      have hlt : curEra + stride - 1 < (e.toNat / stride + 1) * stride := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hStride).mpr hlt)
    have hDiffMul : (e.toNat / stride - lo) * stride ≤ maxWindow := by
      rw [Nat.sub_mul]
      omega
    have hDiffLe : e.toNat / stride - lo ≤ maxWindow / stride :=
      (Nat.le_div_iff_mul_le hStride).mpr hDiffMul
    show e.toNat / stride - lo < maxWindow / stride + 1
    omega
  have hInj : ∀ a ∈ eras, ∀ b ∈ eras, idx a = idx b → a = b := by
    intro a ha b hb hEq
    obtain ⟨hGeA, _, hModA⟩ := hWin a ha
    obtain ⟨hGeB, _, hModB⟩ := hWin b hb
    have hLoLeA : lo ≤ a.toNat / stride := by
      have hdm := Nat.div_add_mod a.toNat stride
      have hcomm : stride * (a.toNat / stride) = (a.toNat / stride) * stride := Nat.mul_comm _ _
      have hlt : curEra + stride - 1 < (a.toNat / stride + 1) * stride := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hStride).mpr hlt)
    have hLoLeB : lo ≤ b.toNat / stride := by
      have hdm := Nat.div_add_mod b.toNat stride
      have hcomm : stride * (b.toNat / stride) = (b.toNat / stride) * stride := Nat.mul_comm _ _
      have hlt : curEra + stride - 1 < (b.toNat / stride + 1) * stride := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hStride).mpr hlt)
    have hqEq : a.toNat / stride = b.toNat / stride := by
      change a.toNat / stride - lo = b.toNat / stride - lo at hEq
      omega
    have hNatEq : a.toNat = b.toNat := by
      have ha' := Nat.div_add_mod a.toNat stride
      have hb' := Nat.div_add_mod b.toNat stride
      rw [hqEq] at ha'
      omega
    cases a; cases b
    simp only [UInt64.toNat] at hNatEq
    exact congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq hNatEq)
  have hMapNodup : (eras.map idx).Nodup := nodup_map_of_injOn idx eras hnd hInj
  have hSub : ∀ x ∈ eras.map idx, x ∈ List.range (maxWindow / stride + 1) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hIdxLt e he)
  have hLe := nodup_length_le (eras.map idx) (List.range (maxWindow / stride + 1)) hMapNodup hSub
  rw [List.length_map, List.length_range] at hLe
  exact hLe

/-- **Coarse-quantized mortal bucket cardinality bound (`active_mortal_buckets_le`).**
Every reachable `MortalNullifierRing` satisfying `MortalRingInv` holds at most
`maxWindow / bucketStride + 1` distinct live mortal buckets simultaneously (e.g., at most `5`
buckets for default `mortalWindowEras = 64, mortalBucketStride = 16`, protecting anonymity set
thickness and shrinking on-spine `MortalRingCommit` state `16x`!). -/
theorem active_mortal_buckets_le {ring : MortalNullifierRing} (hInv : MortalRingInv ring) :
    ring.buckets.length ≤ ring.maxWindow.toNat / ring.bucketStride.toNat + 1 := by
  have h := aligned_buckets_length_le ring.currentEra.toNat ring.maxWindow.toNat
    ring.bucketStride.toNat hInv.hStridePos
    (ring.buckets.map MortalBucket.expiryEra) hInv.nodupEras (fun e he => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
      exact ⟨hInv.allLive b hb, hInv.allInWindow b hb, hInv.allAligned b hb⟩)
  rwa [List.length_map] at h

/-- Concrete corollary for default parameters (`maxWindow = 64, bucketStride = 16`): at most `5`
distinct mortal buckets can ever be live simultaneously. -/
theorem active_mortal_buckets_default_le_five {ring : MortalNullifierRing}
    (hInv : MortalRingInv ring) (hw : ring.maxWindow = 64) (hs : ring.bucketStride = 16) :
    ring.buckets.length ≤ 5 := by
  have h := active_mortal_buckets_le hInv
  rw [hw, hs] at h
  exact h

/-- On-spine `MortalRingCommit` invariant matching `MortalRingInv` for consensus state. -/
structure MortalRingCommitInv (curEra maxWindow stride : UInt64) (r : MortalRingCommit) : Prop where
  hStridePos : 0 < stride.toNat
  nodupEras : (r.buckets.map MortalBucketCommit.expiryEra).Nodup
  allWindow : ∀ b ∈ r.buckets,
    curEra.toNat ≤ b.expiryEra.toNat ∧
    b.expiryEra.toNat ≤ curEra.toNat + maxWindow.toNat ∧
    b.expiryEra.toNat % stride.toNat = 0

/-- Consensus-level bound: every well-formed `MortalRingCommit` carries at most
`maxWindow / stride + 1` live bucket entries on-spine. -/
theorem mortalRingCommit_active_buckets_le {curEra maxWindow stride : UInt64}
    {r : MortalRingCommit} (hInv : MortalRingCommitInv curEra maxWindow stride r) :
    r.buckets.length ≤ maxWindow.toNat / stride.toNat + 1 := by
  have h := aligned_buckets_length_le curEra.toNat maxWindow.toNat stride.toNat hInv.hStridePos
    (r.buckets.map MortalBucketCommit.expiryEra) hInv.nodupEras (fun e he => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
      exact hInv.allWindow b hb)
  rwa [List.length_map] at h

/-- Weakened (INSECURE) insert omitting the `currentEra ≤ exp` window guard, used solely as a
negative-control tooth showing why eviction requires the window guard. -/
def insertMortalNoWindowGuard (ring : MortalNullifierRing) (exp : UInt64)
    (runs : List GapRun) : Option MortalNullifierRing :=
  if !runs.isEmpty then
    let cur := (ring.getBucket exp).getD (MortalBucket.genesis exp ring.MAX)
    match applyRunsChecked cur.leaves runs with
    | none => none
    | some leaves' =>
      let nb : MortalBucket := ⟨exp, leaves', cur.spent ++ batchNullifiers runs⟩
      some { ring with buckets := upsertMortalBucket ring.buckets nb }
  else none

/-- **Negative Tooth (`tooth_eviction_without_window_guard_allows_replay`):**
After inserting `nf = 42` into coarse-aligned bucket `exp = 16` (`16 % 16 = 0`) at era `1` and
advancing to era `17` (evicting bucket `16` to `0` bytes), the real `insertMortal` rejects
replaying `nf = 42` AND rejects unaligned bucket `exp = 17` (`17 % 16 ≠ 0`), whereas omitting the
era window guard (`insertMortalNoWindowGuard`) accepts the replay! -/
theorem tooth_eviction_without_window_guard_allows_replay :
    let r₀ := MortalNullifierRing.empty 1 64 100 16
    ∃ r₁ r₂,
      r₀.insertMortal 17 [⟨0, [42]⟩] = none ∧
      r₀.insertMortal 16 [⟨0, [42]⟩] = some r₁ ∧
      r₁.advanceEra 17 = some r₂ ∧
      r₂.bytesForExpiry 16 = 0 ∧
      r₂.insertMortal 16 [⟨0, [42]⟩] = none ∧
      (insertMortalNoWindowGuard r₂ 16 [⟨0, [42]⟩]).isSome = true := by
  refine ⟨_, _, by decide, rfl, rfl, by decide, by decide, by decide⟩

/-! ## 7. Intra-Batch Ephemeral Note Cut-Elimination (`cutEliminateBatch`) -/

/-- **Preimage injectivity of `encEphemeralNote` (zero hash injectivity assumptions).** -/
theorem encEphemeralNote_inj {a₁ a₂ m₁ m₂ : UInt64} {nf₁ nf₂ : Digest50} {s₁ s₂ : BitVec 256}
    (h : encEphemeralNote a₁ m₁ nf₁ s₁ = encEphemeralNote a₂ m₂ nf₂ s₂) :
    a₁ = a₂ ∧ m₁ = m₂ ∧ nf₁ = nf₂ ∧ s₁ = s₂ := by
  unfold encEphemeralNote at h
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc, List.append_assoc] at h
  have h0 := List.append_cancel_left h
  have hl1 : (natLeBytes 8 a₁.toNat).length = (natLeBytes 8 a₂.toNat).length := by
    simp [natLeBytes_length]
  obtain ⟨haB, h1⟩ := List.append_inj h0 hl1
  have hl2 : (natLeBytes 8 m₁.toNat).length = (natLeBytes 8 m₂.toNat).length := by
    simp [natLeBytes_length]
  obtain ⟨hmB, h2⟩ := List.append_inj h1 hl2
  have hl3 : nf₁.toLeBytes.length = nf₂.toLeBytes.length := by simp
  obtain ⟨hnfB, hsB⟩ := List.append_inj h2 hl3
  have ha1Lt : a₁.toNat < 256 ^ 8 := Nat.lt_of_lt_of_eq a₁.toBitVec.isLt (by decide)
  have ha2Lt : a₂.toNat < 256 ^ 8 := Nat.lt_of_lt_of_eq a₂.toBitVec.isLt (by decide)
  have haNat : a₁.toNat = a₂.toNat := by
    have := congrArg leBytesNat haB
    rw [leBytesNat_natLeBytes, leBytesNat_natLeBytes,
      Nat.mod_eq_of_lt ha1Lt, Nat.mod_eq_of_lt ha2Lt] at this
    exact this
  have hm1Lt : m₁.toNat < 256 ^ 8 := Nat.lt_of_lt_of_eq m₁.toBitVec.isLt (by decide)
  have hm2Lt : m₂.toNat < 256 ^ 8 := Nat.lt_of_lt_of_eq m₂.toBitVec.isLt (by decide)
  have hmNat : m₁.toNat = m₂.toNat := by
    have := congrArg leBytesNat hmB
    rw [leBytesNat_natLeBytes, leBytesNat_natLeBytes,
      Nat.mod_eq_of_lt hm1Lt, Nat.mod_eq_of_lt hm2Lt] at this
    exact this
  have hs1Lt : s₁.toNat < 256 ^ 32 := Nat.lt_of_lt_of_eq s₁.isLt (by decide)
  have hs2Lt : s₂.toNat < 256 ^ 32 := Nat.lt_of_lt_of_eq s₂.isLt (by decide)
  have hsNat : s₁.toNat = s₂.toNat := by
    have := congrArg leBytesNat hsB
    rw [leBytesNat_natLeBytes, leBytesNat_natLeBytes,
      Nat.mod_eq_of_lt hs1Lt, Nat.mod_eq_of_lt hs2Lt] at this
    exact this
  have haEq : a₁ = a₂ := by
    cases a₁; cases a₂; simp only [UInt64.toNat] at haNat
    exact congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq haNat)
  have hmEq : m₁ = m₂ := by
    cases m₁; cases m₂; simp only [UInt64.toNat] at hmNat
    exact congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq hmNat)
  exact ⟨haEq, hmEq, Dsig.Digest50.toLeBytes_inj hnfB, BitVec.eq_of_toNat_eq hsNat⟩

/-- **Constructive Ephemeral-Cut Binding-or-Collision (`ephemeral_cut_binding_or_collision`).**
Two openings authenticating the same ephemeral commitment `cm` bind the exact same
`(asset, amount, nf, salt)` tuple, OR constructively exhibit a `Dsig.Digest50.Collision H`. -/
def ephemeral_cut_binding_or_collision (H : List UInt8 → Digest50)
    (a₁ a₂ m₁ m₂ : UInt64) (nf₁ nf₂ : Digest50) (s₁ s₂ : BitVec 256)
    (hEq : ephemeralNoteCm H a₁ m₁ nf₁ s₁ = ephemeralNoteCm H a₂ m₂ nf₂ s₂) :
    PLift (a₁ = a₂ ∧ m₁ = m₂ ∧ nf₁ = nf₂ ∧ s₁ = s₂) ⊕ Dsig.Digest50.Collision H :=
  if hPre : encEphemeralNote a₁ m₁ nf₁ s₁ = encEphemeralNote a₂ m₂ nf₂ s₂ then
    .inl ⟨encEphemeralNote_inj hPre⟩
  else
    .inr ⟨encEphemeralNote a₁ m₁ nf₁ s₁, encEphemeralNote a₂ m₂ nf₂ s₂, hPre, hEq⟩

/-- One turn's economics paired with its `TurnEnvelope` for intra-batch cut-elimination. -/
structure BatchTurnEcon where
  envelope : TurnEnvelope
  /-- Input legs `(asset, amount)`, positionally aligned with `envelope.nfs`. -/
  inLegs : List (Nat × Nat)
  /-- Output legs `(asset, amount)`, positionally aligned with `envelope.cms`. -/
  outLegs : List (Nat × Nat)
  fee : Nat

/-- Total amount of asset `a` across a list of `(asset, amount)` legs. -/
def sumAsset (a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (asset, amt) :: rest => (if asset = a then amt else 0) + sumAsset a rest

theorem sumAsset_append (a : Nat) : ∀ (xs ys : List (Nat × Nat)),
    sumAsset a (xs ++ ys) = sumAsset a xs + sumAsset a ys
  | [], _ => by simp [sumAsset]
  | (x, m) :: xs, ys => by
    simp only [List.cons_append, sumAsset, sumAsset_append a xs ys]
    omega

/-- Per-asset conservation of one turn paying `t.fee` of `native`. -/
def BatchTurnEcon.Conserves (native : Nat) (t : BatchTurnEcon) : Prop :=
  ∀ a, sumAsset a t.inLegs = sumAsset a t.outLegs + (if a = native then t.fee else 0)

/-- Result of intra-batch cut-elimination (`cutEliminateBatch`). -/
structure CutBatchResult where
  survivingCms : List Digest50
  survivingNfs : List Digest50
  survivingInLegs : List (Nat × Nat)
  survivingOutLegs : List (Nat × Nat)
  totalFeeBurned : Nat
  eliminatedCount : Nat

/-- Validate one intra-batch ephemeral link against both envelopes AND turn legs. -/
def batchEphemeralLinkOk (H : List UInt8 → Digest50) (batch : List BatchTurnEcon)
    (l : EphemeralLink) : Bool :=
  decide (l.producerTurn < l.consumerTurn ∧ l.consumerTurn < batch.length) &&
    match batch[l.producerTurn]?, batch[l.consumerTurn]? with
    | some prod, some cons =>
      match prod.envelope.cms[l.producerOutSlot]?, cons.envelope.nfs[l.consumerInSlot]?,
          prod.outLegs[l.producerOutSlot]?, cons.inLegs[l.consumerInSlot]? with
      | some cmSlot, some nfSlot, some outLeg, some inLeg =>
        cmSlot == l.cm && nfSlot == l.nf &&
          l.cm == ephemeralNoteCm H l.asset l.amount l.nf l.salt &&
          outLeg == (l.asset.toNat, l.amount.toNat) &&
          inLeg == (l.asset.toNat, l.amount.toNat)
      | _, _, _, _ => false
    | _, _ => false

/-- Flatten a list of per-turn lists into `((turnIdx, slotIdx), val)` tagged entries. -/
def tagSlotsAux {α : Type} (tIdx sIdx : Nat) : List α → List ((Nat × Nat) × α)
  | [] => []
  | x :: xs => ((tIdx, sIdx), x) :: tagSlotsAux tIdx (sIdx + 1) xs

def tagBatchAux {α : Type} (tIdx : Nat) (f : BatchTurnEcon → List α) :
    List BatchTurnEcon → List ((Nat × Nat) × α)
  | [] => []
  | t :: ts => tagSlotsAux tIdx 0 (f t) ++ tagBatchAux (tIdx + 1) f ts

/-- Remove the exact tagged slot `key` once from a list of tagged entries (returning `none` if absent). -/
def eraseTagged {α : Type} (key : Nat × Nat) :
    List ((Nat × Nat) × α) → Option (α × List ((Nat × Nat) × α))
  | [] => none
  | (k, v) :: rest =>
    if k == key then some (v, rest)
    else
      match eraseTagged key rest with
      | none => none
      | some (found, rest') => some (found, (k, v) :: rest')

/-- Sequentially cut-eliminate verified ephemeral links from the tagged `(cms, nfs, outLegs, inLegs)`
pools, verifying exact value cancellation at each cut. -/
def applyCutsAux :
    List EphemeralLink →
    List ((Nat × Nat) × Digest50) →
    List ((Nat × Nat) × Digest50) →
    List ((Nat × Nat) × (Nat × Nat)) →
    List ((Nat × Nat) × (Nat × Nat)) →
    Option (List Digest50 × List Digest50 × List (Nat × Nat) × List (Nat × Nat))
  | [], cms, nfs, outLegs, inLegs =>
    some (cms.map Prod.snd, nfs.map Prod.snd, outLegs.map Prod.snd, inLegs.map Prod.snd)
  | l :: ls, cms, nfs, outLegs, inLegs =>
    let pKey := (l.producerTurn, l.producerOutSlot)
    let cKey := (l.consumerTurn, l.consumerInSlot)
    match eraseTagged pKey cms, eraseTagged cKey nfs,
        eraseTagged pKey outLegs, eraseTagged cKey inLegs with
    | some (cm, cms'), some (nf, nfs'), some (oLeg, outLegs'), some (iLeg, inLegs') =>
      if cm == l.cm && nf == l.nf &&
          oLeg == (l.asset.toNat, l.amount.toNat) &&
          iLeg == (l.asset.toNat, l.amount.toNat) then
        applyCutsAux ls cms' nfs' outLegs' inLegs'
      else none
    | _, _, _, _ => none

/-- **Intra-Batch Ephemeral Note Cut-Elimination (`cutEliminateBatch`):**
Cancels every authenticated ephemeral `(cm, nf)` created by turn `i` and spent by turn `j > i`
within the same batch, rejecting any forged, cyclic, unmatched, value-mismatched, or double-cut
link while preserving net conservation `Σδ = 0` and burning 100% of every turn's fee. -/
def cutEliminateBatch (H : List UInt8 → Digest50) (batch : List BatchTurnEcon)
    (links : List EphemeralLink) : Option CutBatchResult :=
  let prodKeys := links.map fun l => (l.producerTurn, l.producerOutSlot)
  let consKeys := links.map fun l => (l.consumerTurn, l.consumerInSlot)
  if links.all (batchEphemeralLinkOk H batch) &&
      allDistinct prodKeys && allDistinct consKeys then
    let cms0 := tagBatchAux 0 (fun t => t.envelope.cms.toList) batch
    let nfs0 := tagBatchAux 0 (fun t => t.envelope.nfs.toList) batch
    let out0 := tagBatchAux 0 BatchTurnEcon.outLegs batch
    let in0 := tagBatchAux 0 BatchTurnEcon.inLegs batch
    match applyCutsAux links cms0 nfs0 out0 in0 with
    | none => none
    | some (sCms, sNfs, sOut, sIn) =>
      some {
        survivingCms := sCms
        survivingNfs := sNfs
        survivingInLegs := sIn
        survivingOutLegs := sOut
        totalFeeBurned := (batch.map BatchTurnEcon.fee).sum
        eliminatedCount := links.length
      }
  else none

private theorem eraseTagged_length {α : Type} (key : Nat × Nat) :
    ∀ (xs : List ((Nat × Nat) × α)) (v : α) (xs' : List ((Nat × Nat) × α)),
      eraseTagged key xs = some (v, xs') → xs'.length + 1 = xs.length
  | [], _, _, h => by simp [eraseTagged] at h
  | (k, x) :: rest, v, xs', h => by
    unfold eraseTagged at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp
    · cases he : eraseTagged key rest with
      | none => simp [he] at h
      | some p =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have ih := eraseTagged_length key rest p.1 p.2 he
        simp only [List.length_cons]
        omega

private theorem eraseTagged_sumAsset (a : Nat) (key : Nat × Nat) :
    ∀ (xs : List ((Nat × Nat) × (Nat × Nat))) (v : Nat × Nat)
      (xs' : List ((Nat × Nat) × (Nat × Nat))),
      eraseTagged key xs = some (v, xs') →
      sumAsset a (xs.map Prod.snd) = (if v.1 = a then v.2 else 0) + sumAsset a (xs'.map Prod.snd)
  | [], _, _, h => by simp [eraseTagged] at h
  | (k, x) :: rest, v, xs', h => by
    unfold eraseTagged at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    · cases he : eraseTagged key rest with
      | none => simp [he] at h
      | some p =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ih := eraseTagged_sumAsset a key rest p.1 p.2 he
        simp only [List.map_cons, sumAsset] at ih ⊢
        omega

private theorem applyCutsAux_props (a : Nat) :
    ∀ (links : List EphemeralLink)
      (cms nfs : List ((Nat × Nat) × Digest50))
      (outLegs inLegs : List ((Nat × Nat) × (Nat × Nat)))
      (sCms sNfs : List Digest50) (sOut sIn : List (Nat × Nat)),
      applyCutsAux links cms nfs outLegs inLegs = some (sCms, sNfs, sOut, sIn) →
      sCms.length + links.length = cms.length ∧
        sNfs.length + links.length = nfs.length ∧
        ∀ d : Nat,
          sumAsset a (inLegs.map Prod.snd) = sumAsset a (outLegs.map Prod.snd) + d →
          sumAsset a sIn = sumAsset a sOut + d
  | [], cms, nfs, outLegs, inLegs, sCms, sNfs, sOut, sIn, h => by
    simp only [applyCutsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨by simp, by simp, fun _ hEq => hEq⟩
  | l :: ls, cms, nfs, outLegs, inLegs, sCms, sNfs, sOut, sIn, h => by
    unfold applyCutsAux at h
    cases hc : eraseTagged (l.producerTurn, l.producerOutSlot) cms with
    | none => simp [hc] at h
    | some pC =>
      cases hn : eraseTagged (l.consumerTurn, l.consumerInSlot) nfs with
      | none => simp [hc, hn] at h
      | some pN =>
        cases ho : eraseTagged (l.producerTurn, l.producerOutSlot) outLegs with
        | none => simp [hc, hn, ho] at h
        | some pO =>
          cases hi : eraseTagged (l.consumerTurn, l.consumerInSlot) inLegs with
          | none => simp [hc, hn, ho, hi] at h
          | some pI =>
            simp only [hc, hn, ho, hi] at h
            split at h
            · rename_i hCond
              simp only [Bool.and_eq_true, beq_iff_eq] at hCond
              obtain ⟨hLenC, hLenN, hBal⟩ :=
                applyCutsAux_props a ls pC.2 pN.2 pO.2 pI.2 sCms sNfs sOut sIn h
              have hEc := eraseTagged_length _ cms pC.1 pC.2 hc
              have hEn := eraseTagged_length _ nfs pN.1 pN.2 hn
              have hEo := eraseTagged_sumAsset a _ outLegs pO.1 pO.2 ho
              have hEi := eraseTagged_sumAsset a _ inLegs pI.1 pI.2 hi
              refine ⟨by simp only [List.length_cons]; omega,
                by simp only [List.length_cons]; omega, fun d hEq => ?_⟩
              apply hBal d
              rw [hEo, hEi, hCond.1.2, hCond.2] at hEq
              omega
            · cases h

private theorem tagSlotsAux_map_snd {α : Type} :
    ∀ (tIdx sIdx : Nat) (xs : List α), (tagSlotsAux tIdx sIdx xs).map Prod.snd = xs
  | _, _, [] => rfl
  | tIdx, sIdx, x :: xs => by
    simp [tagSlotsAux, tagSlotsAux_map_snd tIdx (sIdx + 1) xs]

private theorem tagBatchAux_map_snd {α : Type} (f : BatchTurnEcon → List α) :
    ∀ (tIdx : Nat) (batch : List BatchTurnEcon),
      (tagBatchAux tIdx f batch).map Prod.snd = batch.flatMap f
  | _, [] => rfl
  | tIdx, t :: ts => by
    simp [tagBatchAux, List.map_append, tagSlotsAux_map_snd, tagBatchAux_map_snd f (tIdx + 1) ts]

private theorem batch_sumAsset_conserves (native a : Nat) :
    ∀ (batch : List BatchTurnEcon),
      (∀ t ∈ batch, t.Conserves native) →
      sumAsset a (batch.flatMap BatchTurnEcon.inLegs) =
        sumAsset a (batch.flatMap BatchTurnEcon.outLegs) +
          (if a = native then (batch.map BatchTurnEcon.fee).sum else 0)
  | [], _ => by simp [sumAsset]
  | t :: ts, hCons => by
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, sumAsset_append]
    have ht := hCons t List.mem_cons_self a
    have hts := batch_sumAsset_conserves native a ts (fun x hx => hCons x (List.mem_cons_of_mem _ hx))
    by_cases hna : a = native <;> simp only [hna, ↓reduceIte] at ht hts ⊢ <;> omega

/-- **Cut-Elimination Conservation & I/O Reduction Theorem (`cutEliminateBatch_conserves`):**
If every turn in `batch` conserves every asset while paying `t.fee` of `native`, and
`cutEliminateBatch H batch links = some res`, then:
1. Net multi-asset conservation holds on the surviving legs (`Σδ = 0` for every non-native asset,
   and exact `totalFeeBurned = ∑ t.fee` burned on `native` — both turns' fees remain 100% burned!);
2. Exactly `links.length` intermediate commitments and `links.length` intermediate nullifiers are
   cancelled from the batch's persistent TCT/NFT I/O. -/
theorem cutEliminateBatch_conserves (H : List UInt8 → Digest50) (native : Nat)
    (batch : List BatchTurnEcon) (links : List EphemeralLink) (res : CutBatchResult)
    (hCons : ∀ t ∈ batch, t.Conserves native)
    (hCut : cutEliminateBatch H batch links = some res) :
    (∀ a, sumAsset a res.survivingInLegs =
      sumAsset a res.survivingOutLegs + (if a = native then res.totalFeeBurned else 0)) ∧
      res.totalFeeBurned = (batch.map BatchTurnEcon.fee).sum ∧
      res.survivingCms.length + links.length =
        (batch.flatMap fun t => t.envelope.cms.toList).length ∧
      res.survivingNfs.length + links.length =
        (batch.flatMap fun t => t.envelope.nfs.toList).length := by
  unfold cutEliminateBatch at hCut
  dsimp only at hCut
  split at hCut
  · cases hApp : applyCutsAux links
        (tagBatchAux 0 (fun t => t.envelope.cms.toList) batch)
        (tagBatchAux 0 (fun t => t.envelope.nfs.toList) batch)
        (tagBatchAux 0 BatchTurnEcon.outLegs batch)
        (tagBatchAux 0 BatchTurnEcon.inLegs batch) with
    | none => simp [hApp] at hCut
    | some quad =>
      rcases quad with ⟨sCms, sNfs, sOut, sIn⟩
      simp only [hApp, Option.some.injEq] at hCut
      subst hCut
      have hLen0 := applyCutsAux_props 0 links _ _ _ _ sCms sNfs sOut sIn hApp
      have hCmsLen : (tagBatchAux 0 (fun t => t.envelope.cms.toList) batch).length =
          (batch.flatMap fun t => t.envelope.cms.toList).length := by
        rw [← List.length_map (f := Prod.snd), tagBatchAux_map_snd]
      have hNfsLen : (tagBatchAux 0 (fun t => t.envelope.nfs.toList) batch).length =
          (batch.flatMap fun t => t.envelope.nfs.toList).length := by
        rw [← List.length_map (f := Prod.snd), tagBatchAux_map_snd]
      have hLenC := hLen0.1
      have hLenN := hLen0.2.1
      refine ⟨fun a => ?_, rfl, ?_, ?_⟩
      · have hProps := (applyCutsAux_props a links _ _ _ _ sCms sNfs sOut sIn hApp).2.2
        apply hProps (if a = native then (batch.map BatchTurnEcon.fee).sum else 0)
        rw [tagBatchAux_map_snd, tagBatchAux_map_snd]
        exact batch_sumAsset_conserves native a batch hCons
      · dsimp only; omega
      · dsimp only; omega
  · cases hCut

/-- **Negative Tooth (`tooth_forged_ephemeral_cut_rejected`):**
For ANY hash function `H` separating the honest ephemeral commitment from `999#400`, on a concrete
2-turn batch (`turn 0` creates an ephemeral asset-9 note of amount `40`, `turn 1` spends it, both
burning fee `10`):
1. The honest authenticated link succeeds (`cutEliminateBatch = some res`) with `totalFeeBurned = 20`
   (both turns' fees burned!) and cancels `(cm, nf)` down from 4 to 3;
2. A forged link with wrong `cm` (not matching `turn 0`'s slot) is rejected (`none`);
3. A value-mismatched link claiming `amount = 41` instead of `40` is rejected (`none`);
4. A backward/self-spend link (`producerTurn ≥ consumerTurn`) is rejected (`none`);
5. Double-cutting the same producer output slot into two consumers is rejected (`none`). -/
theorem tooth_forged_ephemeral_cut_rejected (H : List UInt8 → Digest50)
    (hSep : ephemeralNoteCm H 9 40 77#400 99#256 ≠ 999#400) :
    let nfEph : Digest50 := 77#400
    let salt : BitVec 256 := 99#256
    let cmEph : Digest50 := ephemeralNoteCm H 9 40 nfEph salt
    let env0 : TurnEnvelope :=
      { nfs := #[11#400, 12#400], cms := #[cmEph, 13#400], eraIdx := 1, bucket := .small,
        proofDigest := 1#400 }
    let env1 : TurnEnvelope :=
      { nfs := #[nfEph, 22#400], cms := #[23#400, 24#400], eraIdx := 1, bucket := .small,
        proofDigest := 2#400 }
    let t0 : BatchTurnEcon := ⟨env0, [(1, 50), (9, 40)], [(9, 40), (1, 40)], 10⟩
    let t1 : BatchTurnEcon := ⟨env1, [(9, 40), (1, 30)], [(9, 40), (1, 20)], 10⟩
    let batch := [t0, t1]
    let goodLink : EphemeralLink := ⟨0, 0, 1, 0, cmEph, nfEph, 9, 40, salt⟩
    let forgedCmLink : EphemeralLink := ⟨0, 0, 1, 0, 999#400, nfEph, 9, 40, salt⟩
    let forgedAmtLink : EphemeralLink := ⟨0, 0, 1, 0, cmEph, nfEph, 9, 41, salt⟩
    let cyclicLink : EphemeralLink := ⟨1, 0, 0, 0, cmEph, nfEph, 9, 40, salt⟩
    (∃ res, cutEliminateBatch H batch [goodLink] = some res ∧
      res.totalFeeBurned = 20 ∧ res.eliminatedCount = 1 ∧
      res.survivingCms.length = 3 ∧ res.survivingNfs.length = 3) ∧
    cutEliminateBatch H batch [forgedCmLink] = none ∧
    cutEliminateBatch H batch [forgedAmtLink] = none ∧
    cutEliminateBatch H batch [cyclicLink] = none ∧
    cutEliminateBatch H batch [goodLink, ⟨0, 0, 1, 1, cmEph, 22#400, 9, 40, salt⟩] = none := by
  intro nfEph salt cmEph env0 env1 t0 t1 batch goodLink forgedCmLink forgedAmtLink cyclicLink
  have hNe : (cmEph == 999#400) = false := beq_false_of_ne hSep
  let expectedRes : CutBatchResult :=
    { survivingCms := [13#400, 23#400, 24#400]
      survivingNfs := [11#400, 12#400, 22#400]
      survivingInLegs := [(1, 50), (9, 40), (1, 30)]
      survivingOutLegs := [(1, 40), (9, 40), (1, 20)]
      totalFeeBurned := 20
      eliminatedCount := 1 }
  refine ⟨⟨expectedRes, ?_, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp [cutEliminateBatch, batchEphemeralLinkOk, allDistinct, applyCutsAux,
      tagBatchAux, tagSlotsAux, eraseTagged, batch, t0, t1, env0, env1, goodLink,
      cmEph, nfEph, salt, expectedRes]
  · simp [cutEliminateBatch, batchEphemeralLinkOk, batch, t0, t1, env0, env1, forgedCmLink, hNe]
  · simp [cutEliminateBatch, batchEphemeralLinkOk, batch, t0, t1, env0, env1, forgedAmtLink]
  · simp [cutEliminateBatch, batchEphemeralLinkOk, batch, t0, t1, env0, env1, cyclicLink]
  · simp [cutEliminateBatch, allDistinct, goodLink]

/-! ## 10. Global Domain-Separated `NullifierClass` Namespace & `fakeExp` Exact `u64::MAX` KATs -/

/-- Protocol-wide nullifier accumulator class matching Rust `layerless_spine::NullifierClass`. -/
inductive NullifierClass where
  | eternal
  | mortal (alignedExpiryEra : Nat)
  deriving DecidableEq, Repr

def leBytes8Class (n : Nat) : List UInt8 :=
  [UInt8.ofNat n, UInt8.ofNat (n / 256), UInt8.ofNat (n / 256 ^ 2), UInt8.ofNat (n / 256 ^ 3),
   UInt8.ofNat (n / 256 ^ 4), UInt8.ofNat (n / 256 ^ 5), UInt8.ofNat (n / 256 ^ 6), UInt8.ofNat (n / 256 ^ 7)]

def encNullifierClass : NullifierClass → List UInt8
  | .eternal => [0]
  | .mortal exp => 1 :: leBytes8Class exp

def encNfClassed (nk rho : Digest50) (cls : NullifierClass) : List UInt8 :=
  ("NF_CLS_V1".toUTF8.toList) ++ encNullifierClass cls ++
    Dsig.Digest50.toLeBytes nk ++ Dsig.Digest50.toLeBytes rho

def nfOfClassed (H : List UInt8 → Digest50) (nk rho : Digest50) (cls : NullifierClass) : Digest50 :=
  H (encNfClassed nk rho cls)

def NullifierClass.inU64 : NullifierClass → Prop
  | .eternal => True
  | .mortal e => e < 2 ^ 64

theorem MortalBucketCommit.class_inU64 (b : MortalBucketCommit) :
    (NullifierClass.mortal b.expiryEra.toNat).inU64 := b.expiryEra.toBitVec.isLt

/-- Two distinct `NullifierClass`es ALWAYS produce distinct domain-separated byte encodings
(constructive proof: tag byte `0 ≠ 1` separates eternal from mortal, and injective 8-byte LE
encoding separates distinct mortal expiry eras!). -/
theorem encNullifierClass_injective (c1 c2 : NullifierClass)
    (h : encNullifierClass c1 = encNullifierClass c2)
    (hb1 : c1.inU64) (hb2 : c2.inU64) :
    c1 = c2 := by
  cases c1 with
  | eternal =>
    cases c2 with
    | eternal => rfl
    | mortal e2 => simp [encNullifierClass] at h
  | mortal e1 =>
    cases c2 with
    | eternal => simp [encNullifierClass] at h
    | mortal e2 =>
      simp only [encNullifierClass, List.cons.injEq, true_and] at h
      have hdec : ∀ (n : Nat), n < 2 ^ 64 →
          (leBytes8Class n).foldr (fun b acc => b.toNat + 256 * acc) 0 = n := by
        intro n hn
        have hByte : ∀ k : Nat, (UInt8.ofNat k).toNat = k % 256 := fun k => by
          change (BitVec.ofNat 8 k).toNat = k % 256
          simp
        simp only [leBytes8Class, List.foldr, hByte]
        omega
      have h1 := hdec e1 hb1
      have h2 := hdec e2 hb2
      rw [h] at h1
      have hEq : e1 = e2 := h1.symm.trans h2
      subst hEq
      rfl

/-- **Global Nullifier Class Separation or Explicit Collision (`nullifier_class_disjoint_or_collision`):**
Reclassifying a note's nullifier across two distinct `< 2^64` classes (`Eternal` vs `Mortal(E)`,
or `Mortal(E1)` vs `Mortal(E2)`) yields distinct nullifiers OR exhibits an explicit hash collision
on distinct preimages `encNfClassed nk rho c1 ≠ encNfClassed nk rho c2`. -/
theorem nullifier_class_disjoint_or_collision (H : List UInt8 → Digest50)
    (nk rho : Digest50) (c1 c2 : NullifierClass)
    (hne : c1 ≠ c2) (hb1 : c1.inU64) (hb2 : c2.inU64) :
    nfOfClassed H nk rho c1 ≠ nfOfClassed H nk rho c2 ∨
      (encNfClassed nk rho c1 ≠ encNfClassed nk rho c2 ∧
       H (encNfClassed nk rho c1) = H (encNfClassed nk rho c2)) := by
  by_cases hEq : nfOfClassed H nk rho c1 = nfOfClassed H nk rho c2
  · right
    refine ⟨?_, hEq⟩
    intro hPre
    have hTail : encNullifierClass c1 ++ Dsig.Digest50.toLeBytes nk ++ Dsig.Digest50.toLeBytes rho =
        encNullifierClass c2 ++ Dsig.Digest50.toLeBytes nk ++ Dsig.Digest50.toLeBytes rho := by
      unfold encNfClassed at hPre
      simp only [List.append_assoc] at hPre ⊢
      exact List.append_cancel_left hPre
    have hCls : encNullifierClass c1 = encNullifierClass c2 :=
      List.append_cancel_right (List.append_cancel_right hTail)
    exact hne (encNullifierClass_injective c1 c2 hCls hb1 hb2)
  · exact Or.inl hEq

theorem bucket_class_separation (H : List UInt8 → Digest50) (nk rho : Digest50)
    (a b : MortalBucketCommit) (ne : a.expiryEra ≠ b.expiryEra) :
    let x := NullifierClass.mortal a.expiryEra.toNat
    let y := NullifierClass.mortal b.expiryEra.toNat
    nfOfClassed H nk rho x ≠ nfOfClassed H nk rho y ∨
      (encNfClassed nk rho x ≠ encNfClassed nk rho y ∧
       H (encNfClassed nk rho x) = H (encNfClassed nk rho y)) := by
  exact nullifier_class_disjoint_or_collision H nk rho _ _ (by
    intro h
    exact ne (UInt64.toNat_inj.mp (NullifierClass.mortal.inj h))) a.class_inU64 b.class_inU64

/-- Global block-wide nullifier uniqueness predicate across eternal + all live mortal accumulators:
no raw nullifier may appear twice in the block or collide with eternal or any live mortal bucket. -/
def globalBlockNullifiersValid (eternalSpent : List Digest50)
    (liveMortalBuckets : List (Nat × List Digest50))
    (blockEternal : List Digest50)
    (blockMortal : List (Nat × List Digest50)) : Prop :=
  let allBlock := blockEternal ++ blockMortal.flatMap Prod.snd
  allBlock.Nodup ∧
  ∀ nf ∈ allBlock, nf ∉ eternalSpent ∧ ∀ b ∈ liveMortalBuckets, nf ∉ b.2

/-- **Negative Cross-Namespace Double-Spend Tooth (`tooth_cross_namespace_double_spend_rejected`):**
Submitting the same raw nullifier `X` in two different mortal buckets (`expiry = 16` and `32`) OR
in both eternal and a mortal bucket violates `globalBlockNullifiersValid`! -/
theorem tooth_cross_namespace_double_spend_rejected :
    let X : Digest50 := 42#400
    ¬ globalBlockNullifiersValid [] [] [] [(16, [X]), (32, [X])] ∧
    ¬ globalBlockNullifiersValid [] [] [X] [(16, [X])] ∧
    ¬ globalBlockNullifiersValid [] [(16, [X])] [X] [] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [globalBlockNullifiersValid] at h
  · intro h; simp [globalBlockNullifiersValid] at h
  · intro h; simp [globalBlockNullifiersValid] at h

/-- **Exact `u64::MAX` Negative-Exponent Fee KAT (`fakeExp_u64_max_neg_one_kat`):**
Pins the exact Rust/Lean consensus value at `F = 2^64 - 1`, `x = -1`, `den = 1`
(`6_786_177_901_268_885_275 ≈ F / e`), matching Rust's exact `U256` `fake_exp(u64::MAX, -1, 1)`. -/
theorem fakeExp_u64_max_neg_one_kat :
    fakeExp (2 ^ 64 - 1) (-1) 1 = 6786177901268885275 := by
  decide

end PanZk.Layerless.Spine
