import Dsig.Spine.BinPcsPaths
import Dsig.Spine.UniformZkVerifySound
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.BinPcsBinding` — the Merkle event the opening's soundness escapes to, stated

`verify_opening_sound` (`Dsig.Spine.BinPcsVerify`) and `uniformZkVerify_sound_extracts_sat`
(`Dsig.Spine.UniformZkVerifySound`) hold for every escape event `E : Prop`: under
`CWYZ26_AffineBaseFoldSound … E` (the proximity statement, which only has to hold off `E`) and
`¬ E`, they bound the accepting coins. This module names the event the query phase actually
escapes to and states the two results with it as a disjunct of the conclusion, so they assume
nothing about it.

**The event (`MerkleCollision ms r root pf`).** The query phase `BinPcsVerify.queryPhase` checks, per
stage, a merged Merkle multi-opening of the leaves it rebuilt (`openingsOf`: stage `0` from the
base fibers under `root`, the later stages from the rebuilt fibers under `pf.roots`). Every hash it
computes is addressed: a leaf hashes its payload with `(tree, index)` (`hashLeaf`, which is
`hashLeafGf` / `hashLeafExt`), a node its two children with `(tree, level, index)` (`hashNode`), and
the nodes an accepted opening computes are those of the pruned tree it certifies
(`BinPcsPaths.openingTree`, `rootFromOpening_tree`). `MerkleCollision r root pf` says: at two coin
choices at which the query phase accepts `pf`, the hash calls of the two runs contain two different
inputs at one address with equal digests (`LeafCollision`, `NodeCollision`). It is a statement about
finitely many values that `pf` and `root` determine, not about the hash in general (a collision of
`TurboSHAKE256` somewhere always exists), and it is false when the query phase accepts at no coin
(`not_merkleCollision_of_openings_length`). Two accepted runs without it agree on every leaf both
open, which is the binding the proximity statement's proof reads the committed word from
(`BinPcsVerifySound`, item 4 of its module doc; `BinPcsPaths.merge_spec` is the step for one tree).

**The statements.**

* `verify_opening_sound_or_collision`: at every plan-table row, the grinding check and the soundness
  model accept on at most `2^-openingBits` of the joint grinding words and coins, or
  `MerkleCollision r root pf` holds.
* `uniformZkVerify_sound_extracts_sat_or_collision`: an accepting fraction of the `ZKU1` verifier
  above `zku1SoundnessBound` gives a list member whose unmasked projection satisfies the circuit, or
  `MerkleCollision (.turboShake u.row.target.digestBytes) u.row root (pfOf cs)` for some statement coin `cs`.

Both keep the proximity hypothesis `hbf` (`[CWYZ26]`, open; met on the honest branch by
`BinPcsVerifySound.CWYZ26_honest_branch` for every escape event, so also for this one). Fiat–Shamir
is not stated here: both count coins of the interactive verifier.
-/

namespace Dsig.Spine.BinPcsBinding

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps Dsig.Emit Dsig.Crypto.RingSwitchSubfield
open Dsig.Spine Dsig.Spine.BinPcsVerify
open Dsig.Spine.BinPcsPaths (openingTree)
open Dsig.ConcreteSecurity (Frac words)
open Dsig.ConcreteSecurity.BinPcsPlan (Row shippedRows)
open Dsig.Piop.Twist (tuples)

/-! ## The hash calls of the query phase

The event and the theorems about it hold for any permutation: the hashes are those of the
`Permutation` instance in scope (`Permutation.keccak`, `TurboSHAKE256`, when none is given), so the
event is a property of each permutation a Fiat–Shamir statement ranges over. -/

open Dsig.Emit.Duplex (Permutation)

section Generic

variable [Permutation]

theorem hashLeafGf_eq (ms : MerkleSuite) (tree idx : Nat) (vals : List GF2_64) :
    hashLeafGf ms tree idx vals = hashLeaf ms tree idx (vals.flatMap gfBytes) := rfl

theorem hashLeafExt_eq (ms : MerkleSuite) (tree idx : Nat) (vals : List E) :
    hashLeafExt ms tree idx vals = hashLeaf ms tree idx (extsBytes vals) := rfl

/-- One stage's Merkle multi-opening as the query phase checks it: the tree, its height, the opened
leaves `(index, payload)` and the siblings. -/
structure StageOpening where
  tree : Nat
  height : Nat
  leaves : List (Nat × Bytes)
  sibs : List Bytes

/-- The stages after `0` (`merkleGo`'s arguments): tree `s` at height `d - k`, each fiber's symbols
as its leaf payload. -/
def laterStages (pf : Proof) : List Nat → Nat → Nat → List (List Nat × List E) → List StageOpening
  | k :: ks, s, d, (qs, fibers) :: rest =>
    ⟨s, d - k, (qs.zip (chunks (2 ^ k) fibers)).map (fun (q, f) => (q, extsBytes f)),
      (pf.openings.getD s default).sibs⟩ :: laterStages pf ks (s + 1) (d - k) rest
  | _, _, _, _ => []

/-- The Merkle multi-openings `queryPhase r root pf rFold fin qIdx` checks, computed as it computes
them: stage `0` from the base fibers at the sorted, deduplicated queries, the later stages from
`rebuildGo`. -/
def openingsOf (r : Row) (pf : Proof) (rFold : List (E × E)) (qIdx : List Nat) : List StageOpening :=
  let tws := twBases (d0 r) (wordVars r + 1)
  let fc := rFold.toArray
  let qs := dedupSorted (qIdx.mergeSort (· ≤ ·))
  let f0 := r.folds.headD 0
  let op0 := pf.openings.headD default
  let base := chunks (2 ^ f0) op0.base
  let folds0 := (qs.zip base).map fun (q, f) => foldFiber tws fc q f0 0 (f.map ofLimb0)
  let s0 : StageOpening :=
    ⟨0, d0 r - f0, (qs.zip base).map (fun (q, f) => (q, f.flatMap gfBytes)), op0.sibs⟩
  match rebuildGo tws fc pf r.folds.tail 1 f0 qs folds0 with
  | .ok (stages, _, _) => s0 :: laterStages pf r.folds.tail 1 (d0 r - f0) stages
  | .error _ => [s0]

/-- A stage's leaf calls `(tree, index, payload)`. -/
def StageOpening.leafCalls (o : StageOpening) : List (Nat × Nat × Bytes) :=
  o.leaves.map fun (i, p) => (o.tree, i, p)

/-- A stage's node calls `(tree, level, index, left, right)`: those of the pruned tree its opening
certifies when it is accepted (`BinPcsPaths.rootFromOpening_tree`). -/
def StageOpening.nodeCalls (ms : MerkleSuite) (o : StageOpening) : List (Nat × Nat × Nat × Bytes × Bytes) :=
  ((openingTree o.height (o.leaves.map fun (i, p) => (i, hashLeaf ms o.tree i p)) o.sibs).nodes
    ms o.tree o.height 0).map fun (l, i, a, b) => (o.tree, l, i, a, b)

/-- Two different payloads at one leaf address with equal digests. -/
def LeafCollision (ms : MerkleSuite) (S : List (Nat × Nat × Bytes)) : Prop :=
  ∃ tree idx p₁ p₂, (tree, idx, p₁) ∈ S ∧ (tree, idx, p₂) ∈ S ∧ p₁ ≠ p₂ ∧
    hashLeaf ms tree idx p₁ = hashLeaf ms tree idx p₂

/-- Two different child pairs at one node address with equal digests. -/
def NodeCollision (ms : MerkleSuite) (S : List (Nat × Nat × Nat × Bytes × Bytes)) : Prop :=
  ∃ tree lvl idx l₁ r₁ l₂ r₂, (tree, lvl, idx, l₁, r₁) ∈ S ∧ (tree, lvl, idx, l₂, r₂) ∈ S ∧
    (l₁, r₁) ≠ (l₂, r₂) ∧ hashNode ms tree lvl idx l₁ r₁ = hashNode ms tree lvl idx l₂ r₂

/-- The leaf calls of the openings at `(rFold, qIdx)`. -/
def leafCallsOf (r : Row) (pf : Proof) (rFold : List (E × E)) (qIdx : List Nat) :
    List (Nat × Nat × Bytes) :=
  (openingsOf r pf rFold qIdx).flatMap StageOpening.leafCalls

/-- The node calls of the openings at `(rFold, qIdx)`. -/
def nodeCallsOf (ms : MerkleSuite) (r : Row) (pf : Proof) (rFold : List (E × E)) (qIdx : List Nat) :
    List (Nat × Nat × Nat × Bytes × Bytes) :=
  (openingsOf r pf rFold qIdx).flatMap (StageOpening.nodeCalls ms)

/-- **The Merkle event.** At two coin choices at which the query phase accepts `pf` against `root`
with `ms`-byte digests, the hash calls of the two runs hold two different inputs at one address with
equal digests. -/
def MerkleCollision (ms : MerkleSuite) (r : Row) (root : Bytes) (pf : Proof) : Prop :=
  ∃ (rFold₁ : List (E × E)) (fin₁ : List E) (qIdx₁ : List Nat)
    (rFold₂ : List (E × E)) (fin₂ : List E) (qIdx₂ : List Nat),
    queryPhase ms r root pf rFold₁ fin₁ qIdx₁ = .ok () ∧ queryPhase ms r root pf rFold₂ fin₂ qIdx₂ = .ok () ∧
    (LeafCollision ms (leafCallsOf r pf rFold₁ qIdx₁ ++ leafCallsOf r pf rFold₂ qIdx₂) ∨
      NodeCollision ms (nodeCallsOf ms r pf rFold₁ qIdx₁ ++ nodeCallsOf ms r pf rFold₂ qIdx₂))

/-- The query phase refuses a proof with another number of stage openings than the row's stages
at every coin, so for it the event is false: it is not a proposition that holds whatever the proof. -/
theorem not_merkleCollision_of_openings_length (ms : MerkleSuite) (r : Row) (root : Bytes) (pf : Proof)
    (h : pf.openings.length ≠ r.folds.length) : ¬ MerkleCollision ms r root pf := by
  rintro ⟨rFold, fin, qIdx, _, _, _, hacc, _, _⟩
  have hb : (pf.openings.length != r.folds.length || rFold.length != totalFolds r) = true := by
    simp [h]
  unfold queryPhase at hacc
  simp only [hb, ↓reduceIte] at hacc
  cases hacc

/-- A same-address node collision in one stage's tree, between the node calls of two accepted runs,
is the event (the form `BinPcsPaths.CollisionAmong` states for one tree). -/
theorem merkleCollision_of_collisionAmong (ms : MerkleSuite) (r : Row) (root : Bytes) (pf : Proof)
    (rFold₁ : List (E × E)) (fin₁ : List E) (qIdx₁ : List Nat)
    (rFold₂ : List (E × E)) (fin₂ : List E) (qIdx₂ : List Nat)
    (h₁ : queryPhase ms r root pf rFold₁ fin₁ qIdx₁ = .ok ())
    (h₂ : queryPhase ms r root pf rFold₂ fin₂ qIdx₂ = .ok ())
    (o₁ o₂ : StageOpening) (ho₁ : o₁ ∈ openingsOf r pf rFold₁ qIdx₁)
    (ho₂ : o₂ ∈ openingsOf r pf rFold₂ qIdx₂) (htree : o₁.tree = o₂.tree)
    (hc : BinPcsPaths.CollisionAmong ms o₁.tree
      ((openingTree o₁.height (o₁.leaves.map fun (i, p) => (i, hashLeaf ms o₁.tree i p)) o₁.sibs).nodes
          ms o₁.tree o₁.height 0 ++
        (openingTree o₂.height (o₂.leaves.map fun (i, p) => (i, hashLeaf ms o₂.tree i p)) o₂.sibs).nodes
          ms o₂.tree o₂.height 0)) :
    MerkleCollision ms r root pf := by
  obtain ⟨lvl, idx, l₁, r₁, l₂, r₂, hx, hy, hne, heq⟩ := hc
  have mem : ∀ x, x ∈ (openingTree o₁.height (o₁.leaves.map fun (i, p) => (i, hashLeaf ms o₁.tree i p))
        o₁.sibs).nodes ms o₁.tree o₁.height 0 ++
      (openingTree o₂.height (o₂.leaves.map fun (i, p) => (i, hashLeaf ms o₂.tree i p)) o₂.sibs).nodes
        ms o₂.tree o₂.height 0 →
      (o₁.tree, x.1, x.2.1, x.2.2.1, x.2.2.2) ∈
        nodeCallsOf ms r pf rFold₁ qIdx₁ ++ nodeCallsOf ms r pf rFold₂ qIdx₂ := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨o₁, ho₁, List.mem_map.mpr ⟨x, hx, rfl⟩⟩)
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨o₂, ho₂, List.mem_map.mpr ⟨x, ?_, ?_⟩⟩)
      · rw [← htree] at hx ⊢; exact hx
      · simp [htree]
  exact ⟨rFold₁, fin₁, qIdx₁, rFold₂, fin₂, qIdx₂, h₁, h₂, .inr
    ⟨o₁.tree, lvl, idx, l₁, r₁, l₂, r₂, mem _ hx, mem _ hy, hne, heq⟩⟩

/-! ## The opening's soundness, with the event as a disjunct -/

/-- **The running verifier's opening is sound or the Merkle event holds.** At every plan-table row,
with the verifier's own pieces in `binPcsVerifyAt` (those an accept of `BinPcsVerify.verify`
reaches, `verify_accept_binPcsVerifyAt`) and the proof's messages as the prover strategy, the
grinding check and the soundness model accept on at most `2^-184` (classical) or `2^-256` (QROM) of
the joint grinding words and coins, or `MerkleCollision r root pf`.

Who discharges each hypothesis: `hr` is the row's opening statement (`shippedRows_opening_sound`,
the Everyday80 tables' `_opening`); `hK`, `hclLen` are the claims' shape, which `verify` checks
(`claimsBad`); `hfalse` is the statement being false of every list member,
the case soundness is about; `hhonest` holds for every word's member
(`OpeningHonest.honestMember_honest`, the deployed fold `OpeningHonest.honestMembers_deployed`);
`hbf` is `[CWYZ26]` for the running
query phase, open (what its proof takes: `BinPcsVerifySound`'s module doc; it is satisfiable on the
honest branch, `BinPcsVerifySound.CWYZ26_honest_branch`). Fiat–Shamir is not a hypothesis here: the
bound is over the interactive verifier's coins. -/
theorem verify_opening_sound_or_collision (ms : MerkleSuite) (r : Row) (hr : r.OpeningSound)
    (h320 : r.target.fieldBits ≤ 320) (root : Bytes) (pf : Proof)
    (N : Nat) (hN : 0 < N) (claims : List (Claim E))
    (hK : claims.length ≤ Dsig.ConcreteSecurity.BinPcsPlan.Row.maxClaims)
    (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + r.shape.wordVars) (members : List (BinPcsMember bin320))
    (hhonest : ∀ m ∈ members, m.Honest r.shape claims none (finalEvalOf r.finalVars) (wEvalOf claims))
    (hbf : ∀ η α, CWYZ26_AffineBaseFoldSound bin320 r.shape (baseFoldOf ms r root pf η α)
      (members.map BinPcsMember.trueFinal) (MerkleCollision ms r root pf))
    (hfalse : ∀ m ∈ members, ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m.wTable)) :
    let p := r.shape
    let S := BinExt320.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
    let AllCoinsPow := coinPairs (List.range (N * 2 ^ r.powBits)) AllCoins
    let accPow := AllCoinsPow.filter fun c =>
      (c.1 % 2 ^ r.powBits == 0) &&
      binPcsVerifyAt bin320 p claims none (laneEvalsOf pf) (ringPOf r claims none pf) (finalOf pf)
        (finalEvalOf r.finalVars) (wEvalOf claims) (baseFoldOf ms r root pf)
        c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2
    Frac.ofDiv accPow.length AllCoinsPow.length ≤ Frac.twoNeg r.openingBits ∨
      MerkleCollision ms r root pf := by
  intro p S AllCoins AllCoinsPow accPow
  by_cases hc : MerkleCollision ms r root pf
  · exact .inr hc
  · exact .inl (verify_opening_sound ms r hr h320 root pf N hN claims hK hclLen (MerkleCollision ms r root pf)
      members hhonest hbf hfalse hc)

end Generic

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabPiopSound in
/-- **The `ZKU1` verifier extracts a satisfying witness, or the Merkle event holds.** If the
`ZKU1` verifier accepts on more than `zku1SoundnessBound` of its joint statement-and-opening coins,
some member of the `[CWYZ26]` list projects (`extractUniformWitness`) to a witness of `c.Sat pubIo`,
or the opening's query phase has the Merkle event `MerkleCollision (.turboShake u.row.target.digestBytes) u.row root (pfOf cs)` at some
statement coin `cs`.

Who discharges each hypothesis: `hValid`, `hPubLen`, `hRows`, `hMuls`, `hShouts`, `hK`, `hclLen` are
the plan and the circuit's shape (`planDeployableValid`, the layout); `hBind` (`Zku1ClaimBinding`) is
the slab verifier's claim-to-evaluation binding contract (established in general by
`UniformZkVerifySound.zku1ClaimBinding_of_witnessBitClaims`); `hhonest` and `hbf` are as in
`verify_opening_sound_or_collision` (`hbf` open, `[CWYZ26]`); `hAbove` is the case the statement is
about. Fiat–Shamir is not a hypothesis here: the fraction is over the interactive coins. -/
theorem uniformZkVerify_sound_extracts_sat_or_collision
    (u : UniformZkVerifySound.UniformPlanSpec) (hValid : u.Valid)
    (c : SlabCircuit) (P : SlabPlan) (pubIo : List (BitVec 64))
    (hPubLen : pubIo.length = c.pubIoWords.length)
    (rowVars : Nat) (hRows : c.allAndRows.length ≤ 2 ^ rowVars)
    (mulVars : Nat) (hMuls : c.mulRows.length ≤ 2 ^ mulVars)
    (shoutVars : Nat) (hShouts : UniformZkVerifySound.shoutCheckCount c ≤ 2 ^ shoutVars)
    (root : Bytes) (N : Nat) (hN : 0 < N)
    (claimsOf : UniformZkVerifySound.Zku1StmtCoin → List (Claim E))
    (pfOf : UniformZkVerifySound.Zku1StmtCoin → Proof)
    (andP mulP shoutP : List E → List E → UniPoly E)
    (pubIoEval : E → E)
    (andTermEval mulTermEval shoutTermEval : List E → List E → E)
    (hK : ∀ cStmt, (claimsOf cStmt).length ≤ Dsig.ConcreteSecurity.BinPcsPlan.Row.maxClaims)
    (hclLen : ∀ cStmt, ∀ cl ∈ claimsOf cStmt, cl.1.length = 6 + u.row.shape.wordVars)
    (hBind : UniformZkVerifySound.Zku1ClaimBinding u c P pubIo claimsOf pubIoEval
      andTermEval mulTermEval shoutTermEval)
    (members : List (BinPcsMember bin320))
    (hhonest : ∀ cStmt, ∀ m ∈ members,
      m.Honest u.row.shape (claimsOf cStmt) none (finalEvalOf u.row.finalVars) (wEvalOf (claimsOf cStmt)))
    (hbf : ∀ cStmt η α, CWYZ26_AffineBaseFoldSound bin320 u.row.shape
      (baseFoldOf (.turboShake u.row.target.digestBytes) u.row root (pfOf cStmt) η α) (members.map BinPcsMember.trueFinal)
      (∃ cs, MerkleCollision (.turboShake u.row.target.digestBytes) u.row root (pfOf cs)))
    (hAbove :
      let AllZku1 := UniformZkVerifySound.zku1CoinSpace u.row N rowVars mulVars shoutVars
      let acc := AllZku1.filter (UniformZkVerifySound.zku1VerifyAt u root claimsOf pfOf
        andP mulP shoutP pubIoEval andTermEval mulTermEval shoutTermEval)
      UniformZkVerifySound.zku1SoundnessBound u.row members.length pubIo.length rowVars mulVars shoutVars <
        Frac.ofDiv acc.length AllZku1.length) :
    (∃ m ∈ members, c.Sat pubIo (UniformZkVerifySound.extractUniformWitness u P m.wTable)) ∨
      ∃ cs, MerkleCollision (.turboShake u.row.target.digestBytes) u.row root (pfOf cs) := by
  by_cases hc : ∃ cs, MerkleCollision (.turboShake u.row.target.digestBytes) u.row root (pfOf cs)
  · exact .inr hc
  · exact .inl (UniformZkVerifySound.uniformZkVerify_sound_extracts_sat u hValid c P pubIo hPubLen
      rowVars hRows mulVars hMuls shoutVars hShouts root N hN claimsOf pfOf andP mulP shoutP
      pubIoEval andTermEval mulTermEval shoutTermEval hK hclLen hBind
      (∃ cs, MerkleCollision (.turboShake u.row.target.digestBytes) u.row root (pfOf cs))
      hc members hhonest hbf hAbove)

#assert_std_axioms hashLeafGf_eq hashLeafExt_eq not_merkleCollision_of_openings_length
  merkleCollision_of_collisionAmong verify_opening_sound_or_collision
  uniformZkVerify_sound_extracts_sat_or_collision

end Dsig.Spine.BinPcsBinding
