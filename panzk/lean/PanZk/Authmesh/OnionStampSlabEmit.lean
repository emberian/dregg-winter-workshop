import Dsig.Compiler.SlabKeccak

/-!
# Post-Quantum Unlinkable Bandwidth Stamp Membership (`DRGSTMP2`) as one `SlabCircuit`

Replaces classical Blind RSA-2048 stamps with a pure-hash Merkle-anonymous epoch credential
verified in zero knowledge over `TurboSHAKE256` (12 rounds, 50-byte `Digest50`, domain byte `0x1F`).

## Issuance and Spend Protocol

1. **Blind Issuance (1-round, ROS-immune):**
   For a public `(epoch, tier)` desk (fixing `authTicks = tier.max_authorized_ticks` for Mode A
   `EpochPass`, or `0` for Mode B stateless stamps), the client samples a private 256-bit `secret`
   (4 words) and commits
   `leaf = leafHash epoch relayTier authTicks secret`,
   sending only `leaf` to the mint. The mint learns zero bits about `relay_id`, `secret`, or
   `nullifier`, inserts `leaf` into its depth-16 (`65,536`-slot) batch Merkle tree, and signs
   `(epoch, tier, authTicks, batch_id, root)` under that tier's distinct FIPS 204 `ML-DSA-44` key.
2. **Unlinkable Relay Spend:**
   The client reveals `nullifier = nullifierHash epoch relayTier authTicks secret` and proves in
   zero knowledge against `(root, epoch, relayTier, authTicks, nullifier)` that there exist a
   hidden 256-bit `secret` and 16-level authentication path reaching `root` from
   `leafHash epoch relayTier authTicks secret`, with `nullifier = nullifierHash ... secret`.

## Soundness

* `onionStampSlabCircuit_sat_implies_member`: every satisfying trace yields a 4-word `secret`
  and a 16-level path from `leafHash epoch relayTier authTicks secret` to `root`, with
  `nullifier = nullifierHash epoch relayTier authTicks secret`. No hash assumption.
  `onionStampSlabCircuit_sat_implies_path` names the secret and path: the trace's own.
* `onionStamp_batch_sound`: against any mint batch `batch` with root `batchRootOf batch`, a
  satisfying trace either exhibits a collision between two node calls of its own path check
  (`QueryCollision (pathQueries ...)`: the path's node messages and the tree's beside them), or
  its leaf hashing to the empty leaf, or an admitted slot `j < 2^16` whose leaf equals
  `leafHash epoch relayTier authTicks secret` and whose deterministic nullifier equals
  `nullifierHash epoch relayTier authTicks secret`.
* `onionStamp_distinct_nullifiers_collision`: two distinct nullifiers opening the same admitted
  leaf under the same `(epoch, relayTier, authTicks)` are a collision between those two leaf calls.
* `onionStamp_cross_context_collision`: opening the same admitted leaf under two distinct
  `(epoch, relayTier, authTicks)` contexts (e.g. two different relays or two different tiers)
  is a collision between those two leaf calls.
-/

namespace PanZk.Authmesh.OnionStamp

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak

set_option autoImplicit false

/-! ## Constants and word layout -/

/-- `"DRGSTMP2/LEAF/v1"` (`16` bytes). -/
def leafTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x53, 0x54, 0x4D, 0x50, 0x32, 0x2F, 0x4C, 0x45, 0x41, 0x46, 0x2F, 0x76, 0x31]

/-- `"DRGSTMP2/NULLIF/v1"` (`18` bytes). -/
def nfTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x53, 0x54, 0x4D, 0x50, 0x32, 0x2F, 0x4E, 0x55, 0x4C, 0x4C, 0x49, 0x46, 0x2F,
    0x76, 0x31]

/-- `"DRGSTMP2/NODE/v1"` (`16` bytes). -/
def nodeTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x53, 0x54, 0x4D, 0x50, 0x32, 0x2F, 0x4E, 0x4F, 0x44, 0x45, 0x2F, 0x76, 0x31]

/-- `TurboSHAKE256` domain separation byte. -/
def stampDomain : UInt8 := 0x1F

/-- Depth of one mint batch Merkle tree (`2^16 = 65,536` stamps). -/
def stampDepth : Nat := 16

/-- Base words:
  - `0..7`: public batch Merkle root (`Digest50`)
  - `7`: public `epoch`
  - `8`: public `relayTier = relay_id | (tier << 32)`
  - `9`: public `authTicks` (`0` for Mode B; tier denomination for Mode A)
  - `10..14`: private 256-bit client `secret` (4 words)
  - `14..340`: leaf `TurboSHAKE256` commitment gadget (`326` words)
  - `340..666`: nullifier `TurboSHAKE256` commitment gadget (`326` words)
  - `666..`: `stampDepth` Merkle levels, `348` words each. -/
def lfC : Nat := 14
def nfC : Nat := 340
def levelsBase : Nat := 666
def lvlW : Nat := 348

def preimageWords : List Nat := [7, 8, 9, 10, 11, 12, 13]
def secretWords : List Nat := [10, 11, 12, 13]

def lvB (t : Nat) : Nat := levelsBase + lvlW * t
def bW (t : Nat) : Nat := lvB t
def sibW (t k : Nat) : Nat := lvB t + 1 + k
def lW (t k : Nat) : Nat := lvB t + 8 + k
def rW (t k : Nat) : Nat := lvB t + 15 + k
def ndC (t : Nat) : Nat := lvB t + 22

/-- Word `k` of the digest of the commitment gadget at `c` (`commitPubWords c`). -/
def pw (c k : Nat) : Nat := if k < 6 then c + 300 + k else c + 325

/-- Word `k` of the path digest at level `t`: leaf at `t = 0`, then node `t - 1`. -/
def curW : Nat → Nat → Nat
  | 0, k => pw lfC k
  | t + 1, k => pw (ndC t) k

/-! ## Rows -/

/-- `w x = w x >>>ₛ 63`: every bit of `x` equals its top bit (`0` or all-ones). -/
def boolRow (x : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word x) (SlabLin.shift x (.sar 63))

/-- `out = old ^^^ (m &&& (new ^^^ old))`. -/
def muxRow (m new old out : Nat) : SlabAndRow :=
  ⟨SlabLin.word m, (SlabLin.word new).xor (SlabLin.word old),
    (SlabLin.word out).xor (SlabLin.word old)⟩

def nodeWords (t : Nat) : List Nat :=
  (List.range 7).map (lW t) ++ (List.range 7).map (rW t)

def lvlRows (t : Nat) : List SlabAndRow :=
  [boolRow (bW t)] ++
  ((List.range 7).map (fun k => muxRow (bW t) (sibW t k) (curW t k) (lW t k)) ++
  ((List.range 7).map (fun k => muxRow (bW t) (curW t k) (sibW t k) (rW t k)) ++
  emitTurboShake12Commit (ndC t) nodeTag (nodeWords t) stampDomain))

/-- Top of the authentication path equals public root word `k`. -/
def rootRow (k : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word (curW stampDepth k)) (SlabLin.word k)

/-! ## The circuit -/

/-- Public words in order: `root (7) ++ [epoch, relayTier, authTicks] ++ nullifier (7)`. -/
def pubWords : List Nat := List.range 10 ++ commitPubWords nfC

/-- The `DRGSTMP2` Merkle-anonymous stamp circuit (`6,234` words, `5,647` AND rows, `0` reads, `17` pub). -/
def onionStampSlabCircuit : SlabCircuit where
  numWords := levelsBase + lvlW * stampDepth
  pubIoWords := pubWords
  andRows :=
    emitTurboShake12Commit lfC leafTag preimageWords stampDomain ++
    (emitTurboShake12Commit nfC nfTag preimageWords stampDomain ++
    ((List.range stampDepth).flatMap lvlRows ++
    (List.range 7).map rootRow))

/-! ## Specification -/

/-- The 50-byte `TurboSHAKE256` digest of `tag ++ LE bytes of ws`. -/
def wordHash (tag : List UInt8) (ws : List (BitVec 64)) : List (BitVec 64) :=
  turboShake256Block50 (tag ++ ws.flatMap le8) stampDomain

def leafHash (epoch relayTier authTicks : BitVec 64) (secret : List (BitVec 64)) :
    List (BitVec 64) :=
  wordHash leafTag ([epoch, relayTier, authTicks] ++ secret)

def nullifierHash (epoch relayTier authTicks : BitVec 64) (secret : List (BitVec 64)) :
    List (BitVec 64) :=
  wordHash nfTag ([epoch, relayTier, authTicks] ++ secret)

def nodeHash (l r : List (BitVec 64)) : List (BitVec 64) :=
  wordHash nodeTag (l ++ r)

def climbStep (b : Bool) (sib cur : List (BitVec 64)) : List (BitVec 64) :=
  if b then nodeHash sib cur else nodeHash cur sib

def pathRoot : List (Bool × List (BitVec 64)) → List (BitVec 64) → List (BitVec 64)
  | [], leaf => leaf
  | (b, s) :: ps, leaf => climbStep b s (pathRoot ps leaf)

/-- `leaf` has a depth-`stampDepth` authentication path reaching root `R`. -/
def StampMember (R leaf : List (BitVec 64)) : Prop :=
  ∃ ps : List (Bool × List (BitVec 64)),
    ps.length = stampDepth ∧ (∀ p ∈ ps, p.2.length = 7) ∧ pathRoot ps leaf = R

/-! ## Bitwise & word lemmas -/

theorem sar63_bit (x : BitVec 64) (i : Nat) (hi : i < 64) :
    ((SlabShiftOp.sar 63).eval x).getLsbD i = x.getLsbD 63 := by
  show (x.sshiftRight (min (63 : UInt8).toNat 63)).getLsbD i = x.getLsbD 63
  have hm : min (63 : UInt8).toNat 63 = 63 := rfl
  rw [hm, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases h0 : i = 0
  · subst h0; rfl
  · have : ¬ (63 + i < 64) := by omega
    simp [this, hi]

theorem mask_bool {x : BitVec 64} (h : x = (SlabShiftOp.sar 63).eval x) :
    x = 0#64 ∨ x = BitVec.allOnes 64 := by
  have hb : ∀ i, i < 64 → x.getLsbD i = x.getLsbD 63 := by
    intro i hi
    have := congrArg (fun v => v.getLsbD i) h
    rw [this, sar63_bit x i hi]
  cases h63 : x.getLsbD 63
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hb i hi, h63]; simp
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hb i hi, h63, BitVec.getLsbD_allOnes]; simp [hi]

theorem boolRow_sat {w : Nat → BitVec 64} {x : Nat} (h : (boolRow x).Sat w) :
    w x = 0#64 ∨ w x = BitVec.allOnes 64 := by
  unfold boolRow at h
  rw [eqLin_sat_iff, eval_word, eval_shift] at h
  exact mask_bool h

theorem mux_one {g p s : BitVec 64}
    (h : (BitVec.allOnes 64 &&& (g ^^^ p)) ^^^ (s ^^^ p) = 0#64) : s = g := by
  rw [BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at h
  have := congrArg (· ^^^ p) h
  simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this.symm

theorem mux_zero {g p s : BitVec 64}
    (h : (0#64 &&& (g ^^^ p)) ^^^ (s ^^^ p) = 0#64) : s = p := by
  rw [BitVec.zero_and, BitVec.zero_xor, BitVec.xor_eq_zero_iff] at h
  exact h

theorem muxRow_sat_iff (w : Nat → BitVec 64) (m new old out : Nat) :
    (muxRow m new old out).Sat w ↔
      (w m &&& (w new ^^^ w old)) ^^^ (w out ^^^ w old) = 0#64 := by
  simp only [SlabAndRow.Sat, muxRow, eval_xor, eval_word]

theorem muxRow_sel {w : Nat → BitVec 64} {m new old out : Nat} (h : (muxRow m new old out).Sat w) :
    (w m = 0#64 → w out = w old) ∧ (w m = BitVec.allOnes 64 → w out = w new) := by
  rw [muxRow_sat_iff] at h
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [hm] at h; exact mux_zero h
  · rw [hm] at h; exact mux_one h

theorem commitPubWords_eq (c : Nat) : commitPubWords c = (List.range 7).map (pw c) := by
  simp [commitPubWords, pw, List.range_succ]

theorem wordHash_length (tag : List UInt8) (ws : List (BitVec 64)) : (wordHash tag ws).length = 7 :=
  rfl

theorem climbStep_length (b : Bool) (s c : List (BitVec 64)) : (climbStep b s c).length = 7 := by
  cases b <;> rfl

theorem pathRoot_length (ps : List (Bool × List (BitVec 64))) (L : List (BitVec 64))
    (hL : L.length = 7) : (pathRoot ps L).length = 7 := by
  cases ps with
  | nil => exact hL
  | cons p ps => exact climbStep_length _ _ _

/-! ## Decoding a trace -/

def curOf (w : Nat → BitVec 64) (t : Nat) : List (BitVec 64) :=
  (List.range 7).map fun k => w (curW t k)

def sibOf (w : Nat → BitVec 64) (t : Nat) : List (BitVec 64) :=
  (List.range 7).map fun k => w (sibW t k)

def bitOf (x : BitVec 64) : Bool := x.getLsbD 63

def pathOf (w : Nat → BitVec 64) (t : Nat) : List (Bool × List (BitVec 64)) :=
  (List.range t).reverse.map fun u => (bitOf (w (bW u)), sibOf w u)

theorem commit_curOf_succ (w : Nat → BitVec 64) (t : Nat) :
    (commitPubWords (ndC t)).map w = curOf w (t + 1) := by
  rw [commitPubWords_eq, List.map_map]; rfl

theorem commit_curOf_zero (w : Nat → BitVec 64) :
    (commitPubWords lfC).map w = curOf w 0 := by
  rw [commitPubWords_eq, List.map_map]; rfl

theorem level_step (w : Nat → BitVec 64) (t : Nat) (h : ∀ r ∈ lvlRows t, r.Sat w) :
    curOf w (t + 1) = climbStep (bitOf (w (bW t))) (sibOf w t) (curOf w t) := by
  unfold lvlRows at h
  simp only [forall_mem_append', forall_mem_singleton', forall_mem_map_range] at h
  obtain ⟨hb, hl, hr, hc⟩ := h
  have hn := turboShake12Commit_sound _ _ _ _ w hc
  rw [commit_curOf_succ] at hn
  rw [hn]
  have hnw : (nodeWords t).map w =
      ((List.range 7).map fun k => w (lW t k)) ++ (List.range 7).map fun k => w (rW t k) := by
    simp only [nodeWords, List.map_append, List.map_map]; rfl
  rw [hnw]
  rcases boolRow_sat hb with hm | hm
  · have hL : ((List.range 7).map fun k => w (lW t k)) = curOf w t :=
      List.map_congr_left fun k hk => (muxRow_sel (hl k (List.mem_range.1 hk))).1 hm
    have hR : ((List.range 7).map fun k => w (rW t k)) = sibOf w t :=
      List.map_congr_left fun k hk => (muxRow_sel (hr k (List.mem_range.1 hk))).1 hm
    rw [hL, hR, hm]; rfl
  · have hL : ((List.range 7).map fun k => w (lW t k)) = sibOf w t :=
      List.map_congr_left fun k hk => (muxRow_sel (hl k (List.mem_range.1 hk))).2 hm
    have hR : ((List.range 7).map fun k => w (rW t k)) = curOf w t :=
      List.map_congr_left fun k hk => (muxRow_sel (hr k (List.mem_range.1 hk))).2 hm
    rw [hL, hR, hm]; rfl

theorem cur_path (w : Nat → BitVec 64)
    (h : ∀ t, t < stampDepth → ∀ r ∈ lvlRows t, r.Sat w) :
    ∀ t, t ≤ stampDepth → curOf w t = pathRoot (pathOf w t) (curOf w 0)
  | 0, _ => by simp [pathOf, pathRoot]
  | t + 1, ht => by
    rw [level_step w t (h t (by omega)), cur_path w h t (by omega)]
    simp [pathOf, List.range_succ, pathRoot]

theorem pathOf_length (w : Nat → BitVec 64) (t : Nat) : (pathOf w t).length = t := by
  simp [pathOf]

theorem pathOf_sib (w : Nat → BitVec 64) (t : Nat) :
    ∀ p ∈ pathOf w t, p.2.length = 7 := by
  intro p hp
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hp
  simp [sibOf]

/-! ## Circuit Soundness -/

/-- **Circuit soundness with the trace's secret and path named (no hash assumption).** A satisfying
trace `w` on `root ++ [epoch, relayTier, authTicks] ++ nf` has `nf` the nullifier of its secret
words and its own path `pathOf w stampDepth` climbing from their leaf to `root`. -/
theorem onionStampSlabCircuit_sat_implies_path
    (root nf : List (BitVec 64)) (epoch relayTier authTicks : BitVec 64)
    (hroot : root.length = 7) (_hnf : nf.length = 7)
    (w : Nat → BitVec 64)
    (h : onionStampSlabCircuit.Sat (root ++ [epoch, relayTier, authTicks] ++ nf) w) :
    nf = nullifierHash epoch relayTier authTicks (secretWords.map w) ∧
      pathRoot (pathOf w stampDepth) (leafHash epoch relayTier authTicks (secretWords.map w)) =
        root := by
  rw [sat_iff_pubIo] at h
  obtain ⟨hio, hand, -, -⟩ := h
  simp only [onionStampSlabCircuit, pubWords, List.map_append] at hio
  have h10 : (root ++ [epoch, relayTier, authTicks]).length = (List.range 10).length := by
    simp [hroot]
  obtain ⟨hpre, hnf_eq⟩ := List.append_inj hio (by simp [h10])
  have hrange10 : (List.range 10).map w = ((List.range 7).map w) ++ [w 7, w 8, w 9] := by
    simp [List.range_succ]
  rw [hrange10] at hpre
  obtain ⟨hroot_eq, hctx⟩ := List.append_inj hpre (by simp [hroot])
  simp only [List.cons.injEq, and_true] at hctx
  obtain ⟨hepoch, hrt, hat⟩ := hctx
  simp only [onionStampSlabCircuit, SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append,
    forall_mem_append', forall_mem_map_range] at hand
  obtain ⟨hlfc, hnfc, hlvl, htop_rows⟩ := hand
  have hl0 := turboShake12Commit_sound _ _ _ _ w hlfc
  rw [commit_curOf_zero] at hl0
  have hn0 := turboShake12Commit_sound _ _ _ _ w hnfc
  have hpre_map : preimageWords.map w = [epoch, relayTier, authTicks] ++ secretWords.map w := by
    simp [preimageWords, secretWords, hepoch, hrt, hat]
  have hleaf : curOf w 0 = leafHash epoch relayTier authTicks (secretWords.map w) := by
    rw [hl0, hpre_map]; rfl
  have hnull : nf = nullifierHash epoch relayTier authTicks (secretWords.map w) := by
    rw [hnf_eq, hn0, hpre_map]; rfl
  have hlv : ∀ t, t < stampDepth → ∀ r ∈ lvlRows t, r.Sat w := fun t ht r hr =>
    hlvl r (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hr⟩)
  have htop : curOf w stampDepth = root := by
    rw [hroot_eq]
    apply List.map_congr_left
    intro k hk
    have hrk := htop_rows k (List.mem_range.1 hk)
    unfold rootRow at hrk
    rw [eqLin_sat_iff, eval_word, eval_word] at hrk
    exact hrk
  refine ⟨hnull, ?_⟩
  rw [← hleaf, ← cur_path w hlv stampDepth (Nat.le_refl _), htop]

/-- **Circuit soundness (no hash assumption).** A satisfying trace on
`root ++ [epoch, relayTier, authTicks] ++ nf` yields a 4-word `secret` such that
`nf = nullifierHash epoch relayTier authTicks secret` and
`StampMember root (leafHash epoch relayTier authTicks secret)`. -/
theorem onionStampSlabCircuit_sat_implies_member
    (root nf : List (BitVec 64)) (epoch relayTier authTicks : BitVec 64)
    (hroot : root.length = 7) (hnf : nf.length = 7)
    (w : Nat → BitVec 64)
    (h : onionStampSlabCircuit.Sat (root ++ [epoch, relayTier, authTicks] ++ nf) w) :
    ∃ secret : List (BitVec 64), secret.length = 4 ∧
      nf = nullifierHash epoch relayTier authTicks secret ∧
      StampMember root (leafHash epoch relayTier authTicks secret) := by
  obtain ⟨hnull, hpath⟩ :=
    onionStampSlabCircuit_sat_implies_path root nf epoch relayTier authTicks hroot hnf w h
  exact ⟨secretWords.map w, by simp [secretWords], hnull,
    pathOf w stampDepth, pathOf_length w _, pathOf_sib w _, hpath⟩

/-! ## Batch Accumulator Soundness -/

/-- A hash call: a domain tag and a word message. -/
abbrev HashQuery := List UInt8 × List (BitVec 64)

/-- Two distinct messages under one tag with equal `wordHash`, **both drawn from the listed calls**
`qs`. The pair comes from a finite list fixed by the trace and the batch, never from the whole
message space, so this is false whenever the listed calls have pairwise distinct digests. -/
def QueryCollision (qs : List HashQuery) : Prop :=
  ∃ (tag : List UInt8) (a b : List (BitVec 64)),
    (tag, a) ∈ qs ∧ (tag, b) ∈ qs ∧ a ≠ b ∧ wordHash tag a = wordHash tag b

theorem QueryCollision.mono {qs qs' : List HashQuery} (hsub : ∀ q ∈ qs, q ∈ qs')
    (h : QueryCollision qs) : QueryCollision qs' := by
  obtain ⟨tag, a, b, ha, hb, hne, heq⟩ := h
  exact ⟨tag, a, b, hsub _ ha, hsub _ hb, hne, heq⟩

theorem QueryCollision.pair {tag : List UInt8} {a b : List (BitVec 64)} (hne : a ≠ b)
    (heq : wordHash tag a = wordHash tag b) : QueryCollision [(tag, a), (tag, b)] :=
  ⟨tag, a, b, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), hne, heq⟩

theorem not_queryCollision_nil : ¬ QueryCollision [] := by
  rintro ⟨_, _, _, ha, -⟩
  exact nomatch ha

def emptyLeaf : List (BitVec 64) := List.replicate 7 0#64

def treeNode (lf : Nat → List (BitVec 64)) : Nat → Nat → List (BitVec 64)
  | 0, j => lf j
  | k + 1, j => nodeHash (treeNode lf k (2 * j)) (treeNode lf k (2 * j + 1))

def pathIdx : List (Bool × List (BitVec 64)) → Nat → Nat
  | [], j => j
  | (b, _) :: ps, j => pathIdx ps (2 * j + b.toNat)

/-- A mint batch: `some leaf` at an admitted slot, `none` at an empty slot. -/
abbrev StampBatch := Nat → Option (List (BitVec 64))

def batchLeaf (batch : StampBatch) (j : Nat) : List (BitVec 64) :=
  match batch j with
  | none => emptyLeaf
  | some d => d

def batchRootOf (batch : StampBatch) : List (BitVec 64) :=
  treeNode (batchLeaf batch) stampDepth 0

theorem treeNode_length (lf : Nat → List (BitVec 64)) (hlf : ∀ j, (lf j).length = 7) :
    ∀ k j, (treeNode lf k j).length = 7
  | 0, j => hlf j
  | _ + 1, _ => rfl

theorem pathIdx_lt : ∀ (ps : List (Bool × List (BitVec 64))) (j : Nat),
    pathIdx ps j < (j + 1) * 2 ^ ps.length
  | [], j => by simp [pathIdx]
  | (b, _) :: ps, j => by
    have h1 := pathIdx_lt ps (2 * j + b.toNat)
    have hb := Bool.toNat_le b
    have h2 : (2 * j + b.toNat + 1) * 2 ^ ps.length ≤ (j + 1) * 2 ^ (ps.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ ps.length) 2, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    show pathIdx ps (2 * j + b.toNat) < (j + 1) * 2 ^ (ps.length + 1)
    omega

/-- The message a path hashes one level up from `cur`: `cur` is the right child when `b`. -/
def climbMsg (b : Bool) (sib cur : List (BitVec 64)) : List (BitVec 64) :=
  if b then sib ++ cur else cur ++ sib

theorem climbStep_eq (b : Bool) (sib cur : List (BitVec 64)) :
    climbStep b sib cur = wordHash nodeTag (climbMsg b sib cur) := by
  cases b <;> rfl

/-- The node calls of checking a path against the tree over `lf` from node `j`: at each level the
message the path hashes and the message the tree hashes at that position. -/
def pathQueries (lf : Nat → List (BitVec 64)) :
    List (Bool × List (BitVec 64)) → List (BitVec 64) → Nat → List HashQuery
  | [], _, _ => []
  | (b, s) :: ps, L, j =>
    [(nodeTag, climbMsg b s (pathRoot ps L)),
     (nodeTag, treeNode lf ps.length (2 * j) ++ treeNode lf ps.length (2 * j + 1))] ++
      pathQueries lf ps L (2 * j + b.toNat)

/-- **Path extraction.** A path whose root is node `j` of the tree either leads to the tree's
leaf at `pathIdx ps j`, or two of the node calls along that path (the path's own message and the
tree's message at the same position) collide. -/
theorem pathRoot_extract (lf : Nat → List (BitVec 64)) (hlf : ∀ j, (lf j).length = 7) :
    ∀ (ps : List (Bool × List (BitVec 64))) (L : List (BitVec 64)) (j : Nat),
      L.length = 7 → (∀ p ∈ ps, p.2.length = 7) → pathRoot ps L = treeNode lf ps.length j →
      QueryCollision (pathQueries lf ps L j) ∨ L = lf (pathIdx ps j)
  | [], L, j, _, _, h => Or.inr h
  | (b, s) :: ps, L, j, hL, hs, h => by
    have hs0 : s.length = 7 := hs _ (List.mem_cons_self ..)
    have hps : ∀ p ∈ ps, p.2.length = 7 := fun p hp => hs p (List.mem_cons_of_mem _ hp)
    have hX := pathRoot_length ps L hL
    have hT := treeNode_length lf hlf ps.length
    have h' : wordHash nodeTag (climbMsg b s (pathRoot ps L)) =
        wordHash nodeTag (treeNode lf ps.length (2 * j) ++ treeNode lf ps.length (2 * j + 1)) := by
      rw [← climbStep_eq]
      exact h
    have hhead : QueryCollision [(nodeTag, climbMsg b s (pathRoot ps L)),
        (nodeTag, treeNode lf ps.length (2 * j) ++ treeNode lf ps.length (2 * j + 1))] →
        QueryCollision (pathQueries lf ((b, s) :: ps) L j) :=
      QueryCollision.mono fun q hq => List.mem_append_left _ hq
    have htail : QueryCollision (pathQueries lf ps L (2 * j + b.toNat)) ∨
        L = lf (pathIdx ps (2 * j + b.toNat)) →
        QueryCollision (pathQueries lf ((b, s) :: ps) L j) ∨ L = lf (pathIdx ((b, s) :: ps) j) :=
      fun hr => hr.imp_left (QueryCollision.mono fun q hq => List.mem_append_right _ hq)
    by_cases heq : climbMsg b s (pathRoot ps L) =
        treeNode lf ps.length (2 * j) ++ treeNode lf ps.length (2 * j + 1)
    · cases b with
      | false =>
        have hx := (List.append_inj heq (by rw [hX, hT])).1
        exact htail (pathRoot_extract lf hlf ps L (2 * j) hL hps hx)
      | true =>
        have hx := (List.append_inj heq (by rw [hs0, hT])).2
        exact htail (pathRoot_extract lf hlf ps L (2 * j + 1) hL hps hx)
    · exact Or.inl (hhead (QueryCollision.pair heq h'))

theorem batchLeaf_length (batch : StampBatch) (hbatch : ∀ j d, batch j = some d → d.length = 7)
    (j : Nat) : (batchLeaf batch j).length = 7 := by
  unfold batchLeaf
  cases hj : batch j with
  | none => rfl
  | some d => exact hbatch j d hj

/-- **Main Soundness Theorem (`DRGSTMP2`).** Against any mint batch `batch` with root
`batchRootOf batch`, a satisfying trace `w` either exhibits, in its own path check, a collision
between two node calls of that check (`QueryCollision (pathQueries ...)` of the trace's path
`pathOf w stampDepth` from the leaf of its secret words), or its leaf hashing to the empty leaf,
or an admitted slot `j < 2^16` whose leaf equals `leafHash epoch relayTier authTicks secret` for
the trace's secret, whose nullifier is `nf`. -/
theorem onionStamp_batch_sound (batch : StampBatch)
    (hbatch : ∀ j d, batch j = some d → d.length = 7)
    (epoch relayTier authTicks : BitVec 64) (nf : List (BitVec 64)) (hnf : nf.length = 7)
    (w : Nat → BitVec 64)
    (h : onionStampSlabCircuit.Sat
      (batchRootOf batch ++ [epoch, relayTier, authTicks] ++ nf) w) :
    QueryCollision (pathQueries (batchLeaf batch) (pathOf w stampDepth)
        (leafHash epoch relayTier authTicks (secretWords.map w)) 0) ∨
      leafHash epoch relayTier authTicks (secretWords.map w) = emptyLeaf ∨
      ∃ (j : Nat) (secret : List (BitVec 64)),
        j < 2 ^ stampDepth ∧ secret.length = 4 ∧
        batch j = some (leafHash epoch relayTier authTicks secret) ∧
        nf = nullifierHash epoch relayTier authTicks secret := by
  have hroot_len : (batchRootOf batch).length = 7 :=
    treeNode_length (batchLeaf batch) (batchLeaf_length batch hbatch) stampDepth 0
  obtain ⟨hnull, hroot⟩ :=
    onionStampSlabCircuit_sat_implies_path (batchRootOf batch) nf epoch relayTier authTicks
      hroot_len hnf w h
  have hlen : (pathOf w stampDepth).length = stampDepth := pathOf_length w _
  have hroot' : pathRoot (pathOf w stampDepth) (leafHash epoch relayTier authTicks (secretWords.map w)) =
      treeNode (batchLeaf batch) (pathOf w stampDepth).length 0 :=
    hroot.trans (congrArg (fun k => treeNode (batchLeaf batch) k 0) hlen.symm)
  rcases pathRoot_extract (batchLeaf batch) (batchLeaf_length batch hbatch) _ _ 0
    (wordHash_length _ _) (pathOf_sib w _) hroot' with hc | hl
  · exact Or.inl hc
  · have hidx : pathIdx (pathOf w stampDepth) 0 < 2 ^ stampDepth := by
      have := pathIdx_lt (pathOf w stampDepth) 0
      rw [hlen] at this
      simpa using this
    unfold batchLeaf at hl
    cases hj : batch (pathIdx (pathOf w stampDepth) 0) with
    | none =>
      rw [hj] at hl
      exact Or.inr (Or.inl hl)
    | some d =>
      rw [hj] at hl
      dsimp only at hl
      rw [← hl] at hj
      exact Or.inr (Or.inr ⟨_, secretWords.map w, hidx, by simp [secretWords], hj, hnull⟩)

/-- **Single-spend / deterministic-nullifier soundness:** opening the same admitted leaf under the
same `(epoch, relayTier, authTicks)` with two distinct nullifiers is a collision between the two
leaf calls. -/
theorem onionStamp_distinct_nullifiers_collision
    (epoch relayTier authTicks : BitVec 64) (s1 s2 : List (BitVec 64))
    (hleaf : leafHash epoch relayTier authTicks s1 = leafHash epoch relayTier authTicks s2)
    (hne : nullifierHash epoch relayTier authTicks s1 ≠ nullifierHash epoch relayTier authTicks s2) :
    QueryCollision [(leafTag, [epoch, relayTier, authTicks] ++ s1),
      (leafTag, [epoch, relayTier, authTicks] ++ s2)] := by
  have hseq : [epoch, relayTier, authTicks] ++ s1 ≠ [epoch, relayTier, authTicks] ++ s2 := by
    intro heq
    have hs : s1 = s2 := List.append_cancel_left heq
    subst hs
    exact hne rfl
  exact QueryCollision.pair hseq hleaf

/-- **Relay-binding & tier-binding soundness:** opening the same admitted leaf under two distinct
`(epoch, relayTier, authTicks)` tuples (different relay, epoch, tier, or denomination) is a
collision between the two leaf calls. -/
theorem onionStamp_cross_context_collision
    (e1 rt1 at1 e2 rt2 at2 : BitVec 64) (s1 s2 : List (BitVec 64))
    (hleaf : leafHash e1 rt1 at1 s1 = leafHash e2 rt2 at2 s2)
    (hne : (e1, rt1, at1) ≠ (e2, rt2, at2)) :
    QueryCollision [(leafTag, [e1, rt1, at1] ++ s1), (leafTag, [e2, rt2, at2] ++ s2)] := by
  have hmsg : [e1, rt1, at1] ++ s1 ≠ [e2, rt2, at2] ++ s2 := by
    intro heq
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨he, hrt, hat, -⟩ := heq
    exact hne (by rw [he, hrt, hat])
  exact QueryCollision.pair hmsg hleaf

/-! ## Emission -/

/-- `SLBC` v1 bytes of `onionStampSlabCircuit`. -/
def onionStampSlbc : ByteArray := encodeSlabCircuitSlbc onionStampSlabCircuit

/-- Write the pinned `DRGSTMP2` circuit's `SLBC` bytes to `out`. -/
def emitMain (args : List String) : IO UInt32 := do
  match args with
  | [out] =>
    let c := onionStampSlabCircuit
    IO.FS.writeBinFile out onionStampSlbc
    IO.println s!"onion-stamp slbc: words {c.numWords} and-rows {c.andRows.length} reads {c.shoutReads.length} pub {c.pubIoWords.length}"
    return 0
  | _ =>
    IO.eprintln "usage: OUT.slbc"
    return 2

end PanZk.Authmesh.OnionStamp
