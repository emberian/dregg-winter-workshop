import PanZk.Zkvm.SortedGapNft

/-!
# `PanZk.Layerless.SpineTransition` — the pruned spine state and its one transition

The spine holds only what Tier 2 (`NecessityLaws`) forces into common knowledge:

```
NecessityState = (tctRoot, nftRoot, nftNextFree, eraRing, feeExcess, height, cumWork,
                  weightRegistryRoot)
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
* `envelope_fee_uniform`, `rank_collapse`: the fee is the same for every envelope of one
  `(era, bucket)`, and a 3-resource price vector is only observable through one scalar per bucket.
* `spineStep_*`: the transition advances height, telescopes the fee excess, never decreases
  cumulative work, verifies every turn at its era-pinned fee, and, through
  `batch_insert_sound_or_collision`, inserts only fresh nullifiers or exhibits a Merkle collision.
-/

namespace PanZk.Layerless.Spine

open PanZk.Zkvm.SortedGapNft

set_option autoImplicit false
set_option linter.deprecated false

/-! ## 1. Words and digests -/

/-- 400-bit `TurboSHAKE256` digest. -/
structure Digest50 where
  bytes : Vector UInt8 50
  deriving DecidableEq, Repr

/-- Big-endian value of a digest, the key order of the sorted-gap tree. -/
def Digest50.toNat (d : Digest50) : Nat :=
  d.bytes.toList.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Cumulative work counter. -/
abbrev UInt128 := BitVec 128

/-! ## 2. State, era ring and envelope -/

/-- The era clock. `anchors` holds recent `(TCT root at era start, fee excess at era start)`,
most recent first. -/
structure EraRing where
  era : UInt64
  anchors : List (Digest50 × Int64)
  deriving Repr

structure NecessityState where
  tctRoot : Digest50
  nftRoot : Digest50
  nftNextFree : UInt64
  eraRing : EraRing
  feeExcess : Int64
  height : UInt64
  cumWork : UInt128
  weightRegistryRoot : Digest50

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

def TurnEnvelope.wellShaped (t : TurnEnvelope) : Bool :=
  t.nfs.size == t.bucket.k && t.cms.size == t.bucket.k

/-- What an observer sees of an envelope besides opaque digests. -/
def TurnEnvelope.silhouette (t : TurnEnvelope) : EnvelopeBucket × Nat × Nat × UInt8 :=
  (t.bucket, t.nfs.size, t.cms.size, t.eraIdx)

/-- **Uniform silhouette (`silhouette_uniform`).** Two well-shaped envelopes of one bucket and era
are indistinguishable apart from their digests. -/
theorem silhouette_uniform (t₁ t₂ : TurnEnvelope) (h₁ : t₁.wellShaped = true)
    (h₂ : t₂.wellShaped = true) (hb : t₁.bucket = t₂.bucket) (he : t₁.eraIdx = t₂.eraIdx) :
    t₁.silhouette = t₂.silhouette := by
  simp only [TurnEnvelope.wellShaped, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
  simp only [TurnEnvelope.silhouette, h₁.1, h₁.2, h₂.1, h₂.2, hb, he]

/-! ## 3. Reorg-invariant nullifier derivation -/

/-- Domain tags `"RHO"` and `"NF"`. -/
def tagRho : List UInt8 := [82, 72, 79]
def tagNf : List UInt8 := [78, 70]

/-- `"RHO" ‖ nf_in₀ ‖ j` with the output slot `j < 256` as one byte (a bucket has at most 8). -/
def encRho (nf0 : Digest50) (j : Nat) : List UInt8 := tagRho ++ nf0.bytes.toList ++ [UInt8.ofNat j]

/-- `"NF" ‖ nk ‖ ρ`. -/
def encNf (nk rho : Digest50) : List UInt8 := tagNf ++ nk.bytes.toList ++ rho.bytes.toList

def rhoOf (H : List UInt8 → Digest50) (nf0 : Digest50) (j : Nat) : Digest50 := H (encRho nf0 j)

def nfOf (H : List UInt8 → Digest50) (nk rho : Digest50) : Digest50 := H (encNf nk rho)

/-- An explicit collision of `H`. -/
structure Collision (H : List UInt8 → Digest50) where
  x : List UInt8
  y : List UInt8
  ne : x ≠ y
  eq : H x = H y

theorem digest_toList_inj {a b : Digest50} (h : a.bytes.toList = b.bytes.toList) : a = b := by
  cases a with | mk va => cases b with | mk vb =>
  congr 1
  exact Vector.toList_inj.mp h

theorem encRho_inj {a b : Digest50} {i j : Nat} (hi : i < 256) (hj : j < 256)
    (h : encRho a i = encRho b j) : a = b ∧ i = j := by
  simp only [encRho, tagRho, List.cons_append, List.cons.injEq, true_and,
    List.nil_append] at h
  have hl : a.bytes.toList.length = b.bytes.toList.length := by simp
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  refine ⟨digest_toList_inj h1, ?_⟩
  simp only [List.cons.injEq, and_true] at h2
  have := congrArg UInt8.toNat h2
  rw [UInt8.toNat_ofNat_of_lt' hi, UInt8.toNat_ofNat_of_lt' hj] at this
  exact this

theorem encNf_inj {a b c d : Digest50} (h : encNf a c = encNf b d) : a = b ∧ c = d := by
  simp only [encNf, tagNf, List.cons_append, List.cons.injEq, true_and,
    List.nil_append] at h
  have hl : a.bytes.toList.length = b.bytes.toList.length := by simp
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  exact ⟨digest_toList_inj h1, digest_toList_inj h2⟩

/-- **Distinct `(nf_in₀, j)` give distinct `ρ`, or a collision (`rho_distinct_or_collision`).** -/
def rho_distinct_or_collision (H : List UInt8 → Digest50) (a b : Digest50) (i j : Nat)
    (hi : i < 256) (hj : j < 256) (hne : (a, i) ≠ (b, j)) :
    PLift (rhoOf H a i ≠ rhoOf H b j) ⊕ Collision H :=
  if heq : rhoOf H a i = rhoOf H b j then
    .inr ⟨encRho a i, encRho b j, fun e => by
      obtain ⟨h1, h2⟩ := encRho_inj hi hj e
      exact hne (by rw [h1, h2]), heq⟩
  else .inl ⟨heq⟩

/-- **Distinct output slots give distinct nullifiers, or a collision
(`nf_distinct_or_collision`).** The spending key `nk` may be shared or not. -/
def nf_distinct_or_collision (H : List UInt8 → Digest50) (nk nk' a b : Digest50) (i j : Nat)
    (hi : i < 256) (hj : j < 256) (hne : (a, i) ≠ (b, j)) :
    PLift (nfOf H nk (rhoOf H a i) ≠ nfOf H nk' (rhoOf H b j)) ⊕ Collision H :=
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

/-! ## 5. The transition -/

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

structure SpineBlock where
  turns : List TurnEnvelope
  nftRuns : List (RunProof Digest50)
  postNftRoot : Digest50
  work : Nat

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

/-- Fee under a 3-resource price vector `p` for a bucket with resource vector `r`. -/
def fee3 (p r : Fin 3 → Nat) : Nat := p 0 * r 0 + p 1 * r 1 + p 2 * r 2

/-- **Rank collapse (`rank_collapse`).** With uniform per-bucket envelopes, two resource price
vectors that agree on each bucket's scalar fee charge every envelope identically: three prices
buy one observable scalar per bucket. -/
theorem rank_collapse (res : EnvelopeBucket → Fin 3 → Nat) (p p' : Fin 3 → Nat)
    (hagree : ∀ b, fee3 p (res b) = fee3 p' (res b)) (t : TurnEnvelope) :
    fee3 p (res t.bucket) = fee3 p' (res t.bucket) := hagree t.bucket

def blockNfs (blk : SpineBlock) : List Nat :=
  blk.turns.flatMap fun t => t.nfs.toList.map Digest50.toNat

def blockCms (blk : SpineBlock) : List Digest50 := blk.turns.flatMap fun t => t.cms.toList

def blockGas (P : SpineParams) (blk : SpineBlock) : Int :=
  (blk.turns.map fun t => P.bucketWeight t.bucket).sum

def turnOk (P : SpineParams) (s : NecessityState) (t : TurnEnvelope) : Bool :=
  t.wellShaped && t.eraIdx == eraTag s && P.verifyTurn (pinned s).1 (envelopeFee P s t) t

def nftOk (P : SpineParams) (s : NecessityState) (blk : SpineBlock) : Bool :=
  if blockNfs blk = [] then blk.postNftRoot == s.nftRoot
  else verifyBatchInsert P.HLeaf P.HNode P.MAX P.depth s.nftRoot blk.postNftRoot
    s.nftNextFree.toNat (s.nftNextFree.toNat + (blockNfs blk).length) (blockNfs blk) blk.nftRuns

/-- New fee excess, as an integer. -/
def newExcess (P : SpineParams) (s : NecessityState) (blk : SpineBlock) : Int :=
  s.feeExcess.toInt + (blockGas P blk - P.target)

def stepOk (P : SpineParams) (s : NecessityState) (blk : SpineBlock) : Bool :=
  blk.turns.all (turnOk P s) && nftOk P s blk &&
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
  { tctRoot := tct'
    nftRoot := blk.postNftRoot
    nftNextFree := UInt64.ofNat (s.nftNextFree.toNat + (blockNfs blk).length)
    eraRing := nextEraRing P s tct' ex'
    feeExcess := ex'
    height := UInt64.ofNat (s.height.toNat + 1)
    cumWork := BitVec.ofNat 128 (s.cumWork.toNat + blk.work)
    weightRegistryRoot := s.weightRegistryRoot }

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
      s.height.toNat + 1 < 2 ^ 64 ∧ s.cumWork.toNat + blk.work < 2 ^ 128 := by
  simp only [stepOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **Height advances by one (`spineStep_height`).** -/
theorem spineStep_height {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (h : spineStep P s blk = some s') : s'.height.toNat = s.height.toNat + 1 := by
  obtain ⟨hok, rfl⟩ := spineStep_some h
  obtain ⟨_, _, _, _, hh, _⟩ := stepOk_parts hok
  simp [post, Nat.mod_eq_of_lt hh]

/-- **Cumulative work adds the block's work (`spineStep_cumWork`).** -/
theorem spineStep_cumWork {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (h : spineStep P s blk = some s') : s'.cumWork.toNat = s.cumWork.toNat + blk.work := by
  obtain ⟨hok, rfl⟩ := spineStep_some h
  obtain ⟨_, _, _, _, _, hw⟩ := stepOk_parts hok
  simp [post, Nat.mod_eq_of_lt hw]

/-- **The fee excess telescopes exactly (`spineStep_excess`).** -/
theorem spineStep_excess {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (h : spineStep P s blk = some s') :
    s'.feeExcess.toInt = s.feeExcess.toInt + (blockGas P blk - P.target) := by
  obtain ⟨hok, rfl⟩ := spineStep_some h
  obtain ⟨_, _, _, ⟨h1, h2⟩, _, _⟩ := stepOk_parts hok
  exact Int64.toInt_ofInt_of_le h1 h2

/-- **Every turn is verified at its era-pinned fee (`spineStep_turns_verified`).** -/
theorem spineStep_turns_verified {P : SpineParams} {s s' : NecessityState} {blk : SpineBlock}
    (h : spineStep P s blk = some s') (t : TurnEnvelope) (ht : t ∈ blk.turns) :
    t.wellShaped = true ∧ t.eraIdx = eraTag s ∧
      P.verifyTurn (pinned s).1 (envelopeFee P s t) t = true := by
  obtain ⟨hok, _⟩ := spineStep_some h
  have := (stepOk_parts hok).1 t ht
  simp only [turnOk, Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- **Nullifier freshness or a Merkle collision (`spineStep_nf_fresh_or_collision`).** Given a
pre-state tree whose root is the state's `nftRoot` and which partitions the key domain around the
spent set, an accepted block with nullifiers inserts only fresh, pairwise distinct ones, and the
post-state commits to a tree that still partitions the domain around `spent ++ blockNfs`, unless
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

end PanZk.Layerless.Spine
