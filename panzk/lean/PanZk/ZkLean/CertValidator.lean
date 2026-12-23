import PanZk.ZkLean.SemVmBookSoundBase

/-!
# `PanZk.ZkLean.CertValidator`: a checker for the statement of a `.zolean` certificate

A `.zolean` certificate names its statement by digests that the Rust exporter computes. This module
recomputes them from declarations the Lean kernel checker accepts, so the exporter need not be trusted
for what the certificate states.

1. **The target (`ZoleanTargetTriple`).** Three 48-byte digests of the environment table, the goal and
   the inductive declarations.
   - `ZoleanEnvEntry.leafHash` hashes the five `ZLENVLF1` leaf kinds (`DeclTyping`, `DeclDelta`,
     `RecRuleSchema`, `NatConfig`, `OpaqueSubterm`). `computeEnvRoot48` and `computeGoalHash48` follow
     `HolographicEnv::build` and `ZoleanWitness::compute_goal_hash` in `panzk-zkvm`.
   - `computeInductivesDigest48` chains the leaf hashes of the inductive, constructor and recursor
     entries, carrying the whole 256-bit state. Only this module computes it. Two tables with equal
     digests have the same such leaves in the same order, or two of the blocks hashed collide
     (`computeInductivesDigest48_binding`).
2. **Replay (`replayValidatedDecls`).** Each `ValidatedDecl` goes through `PanZk.ZkLean.checkDecl`
   (positivity, universes, the large-elimination guard `smallOnlyOf`, recursors synthesized by
   `synthBlock`) or `SemVmBook.admitStdAxiom` (`propext`, `Classical.choice`, `Quot.sound`).
3. **The validators.** `validateZoleanTarget` checks that every table entry denotes a declaration of the
   replayed environment, that no entry is a synthetic axiom, that the goal is a closed proposition, and
   that the three digests are the target's. `validateSupplyChainCert` does so for a goal
   `SafetySpec artifactCode` and also requires `artifactCode` to be a closed constructor normal form.
4. **Soundness.** `validateZoleanTarget_sound`, `validateSupplyChainCert_sound`, and the `tooth_*`
   theorems, each of which names an input the validators refuse.
-/

namespace PanZk.ZkLean.CertValidator

open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook
open PanZk.ZkLean.SemVmBookSound

set_option autoImplicit false

/-! ## 1. Holographic Environment Entries & 48-Byte Target Commitments -/

/-- Domain tag `"ZLINDDG1"` for the 48-byte `trusted_inductives_digest` sponge chain. -/
def domIndDigest : BitVec 64 := 0x5A4C494E44444731#64

/-- Declaration kind byte matching `ZoleanDeclKind` in `zolean.rs`. -/
inductive ZoleanDeclKind where
  | axiomDecl
  | defn
  | inductiveTy
  | ctor
  | recursor
  | stdAxiom
  deriving DecidableEq, Repr, Inhabited

def ZoleanDeclKind.toByte : ZoleanDeclKind → BitVec 64
  | .axiomDecl   => 0#64
  | .defn        => 1#64
  | .inductiveTy => 2#64
  | .ctor        => 3#64
  | .recursor    => 4#64
  | .stdAxiom    => 5#64

def ZoleanDeclKind.isInductiveHeader : ZoleanDeclKind → Bool
  | .inductiveTy | .ctor | .recursor => true
  | _ => false

/-- Holographic Merkle leaf entry matching `ZoleanEnvEntry` in `zolean.rs`. -/
inductive ZoleanEnvEntry where
  | declTyping (constId : Nat) (numUs : Nat) (declKind : ZoleanDeclKind) (rawHash : Hash256)
  | declDelta (constId : Nat) (numUs : Nat) (rawHash : Hash256)
  | recRuleSchema (recId ctorId numUs nBeforeMajor nCtorArgs nKeepPre nDropParams : Nat)
      (rawRhsHash : Hash256)
  | natConfig (natId zeroId succId addId mulId : Nat)
  | opaqueSubterm (summaryLo32 : BitVec 64) (eh : Hash256)
  deriving DecidableEq, Repr, Inhabited

/-- 256-bit `ZLENVLF1` leaf hash matching `ZoleanEnvEntry::leaf_hash` in `zolean.rs`. -/
def ZoleanEnvEntry.leafHash (H : Sponge64) : ZoleanEnvEntry → Hash256
  | .declTyping constId numUs dk rh =>
      let metaWord := (BitVec.ofNat 64 numUs &&& 0xFF#64) ||| (dk.toByte <<< 8)
      H (domEnvLeaf, 0#64, BitVec.ofNat 64 constId, metaWord, rh.1, rh.2.1, rh.2.2.1, rh.2.2.2)
  | .declDelta constId numUs rh =>
      let metaWord := (BitVec.ofNat 64 numUs &&& 0xFF#64) ||| (1#64 <<< 8)
      H (domEnvLeaf, 1#64, BitVec.ofNat 64 constId, metaWord, rh.1, rh.2.1, rh.2.2.1, rh.2.2.2)
  | .recRuleSchema recId ctorId numUs nBM nCA nKP nDP rrh =>
      let fw3 := (BitVec.ofNat 64 nBM &&& 0xFFFF#64) |||
        ((BitVec.ofNat 64 nCA &&& 0xFFFF#64) <<< 16) |||
        ((BitVec.ofNat 64 nKP &&& 0xFFFF#64) <<< 32) |||
        ((BitVec.ofNat 64 nDP &&& 0xFFFF#64) <<< 48)
      let sch := H (fw3, BitVec.ofNat 64 nKP, BitVec.ofNat 64 ctorId,
        BitVec.ofNat 64 numUs &&& 0xFF#64, rrh.1, rrh.2.1, rrh.2.2.1, rrh.2.2.2)
      H (domEnvLeaf, 2#64, BitVec.ofNat 64 recId, BitVec.ofNat 64 ctorId,
        sch.1, sch.2.1, sch.2.2.1, sch.2.2.2)
  | .natConfig natId zeroId succId addId mulId =>
      H (domEnvLeaf, 3#64, BitVec.ofNat 64 natId, BitVec.ofNat 64 zeroId,
        BitVec.ofNat 64 succId, BitVec.ofNat 64 addId, BitVec.ofNat 64 mulId, 0#64)
  | .opaqueSubterm summaryLo32 eh =>
      H (domEnvLeaf, 4#64, 0#64, summaryLo32 &&& 0xFFFFFFFF#64,
        eh.1, eh.2.1, eh.2.2.1, eh.2.2.2)

/-- True iff an entry is NOT an unchecked synthetic `ZoleanDeclKind.axiomDecl`. -/
def ZoleanEnvEntry.isSyntheticAxiomFree : ZoleanEnvEntry → Bool
  | .declTyping _ _ .axiomDecl _ => false
  | _ => true

/-- True iff an entry belongs to the inductive/constructor/recursor header slice. -/
def ZoleanEnvEntry.isInductiveSlice : ZoleanEnvEntry → Bool
  | .declTyping _ _ dk _ => dk.isInductiveHeader
  | .recRuleSchema ..    => true
  | _                    => false

/-- Build a binary `MerkleTree H d` over `[base .. base + 2^d)` reading `leaves[i]` (padded with
`zeroHash256`), matching `MerkleTable::build` in `zolean.rs`. -/
def buildMerkleSubtree (H : Sponge64) (leaves : List Hash256) :
    (d : Nat) → (base : Nat) → MerkleTree H d
  | 0, base => .leaf (leaves.getD base zeroHash256)
  | d + 1, base =>
      .branch (buildMerkleSubtree H leaves d base)
              (buildMerkleSubtree H leaves d (base + 2 ^ d))

theorem buildMerkleSubtree_getLeaf (H : Sponge64) (leaves : List Hash256) :
    ∀ (d base idx : Nat), idx < 2 ^ d →
      (buildMerkleSubtree H leaves d base).getLeaf idx = leaves.getD (base + idx) zeroHash256
  | 0, base, idx, hlt => by
      have h0 : idx = 0 := by simp [Nat.pow_zero] at hlt; omega
      subst h0
      simp [buildMerkleSubtree, MerkleTree.getLeaf]
  | d + 1, base, idx, hlt => by
      simp only [buildMerkleSubtree, MerkleTree.getLeaf]
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases h : idx < 2 ^ d
      · simp only [h, ↓reduceIte]
        exact buildMerkleSubtree_getLeaf H leaves d base idx h
      · simp only [h, ↓reduceIte]
        have hsub : idx - 2 ^ d < 2 ^ d := by rw [hpow] at hlt; omega
        rw [buildMerkleSubtree_getLeaf H leaves d (base + 2 ^ d) (idx - 2 ^ d) hsub]
        have hadd : base + 2 ^ d + (idx - 2 ^ d) = base + idx := by omega
        rw [hadd]

/-- Smallest Merkle depth `d ≤ 30` such that `n ≤ 2^d` (`0` for `n ≤ 1`). -/
def merkleDepthOf (n : Nat) : Nat :=
  let rec go (fuel d : Nat) : Nat :=
    if n ≤ 2 ^ d then d
    else match fuel with
      | 0 => d
      | fuel' + 1 => go fuel' (d + 1)
  go 30 0

/-- 48-byte `env_root` commitment matching `HolographicEnv::build` in `zolean.rs`. -/
def computeEnvRoot48 (H : Sponge64) (entries : List ZoleanEnvEntry) : Digest48 :=
  let normEntries :=
    if entries.isEmpty then [ZoleanEnvEntry.opaqueSubterm 0#64 zeroHash256] else entries
  let leaves := normEntries.map (ZoleanEnvEntry.leafHash H)
  let d := merkleDepthOf leaves.length
  let tree := buildMerkleSubtree H leaves d 0
  let r := tree.root
  let countBv := BitVec.ofNat 64 normEntries.length
  let dBv := BitVec.ofNat 64 d
  let lo := H (domEnvRoot, dBv, countBv, r.1, r.2.1, r.2.2.1, r.2.2.2, 0#64)
  let hi := H (domEnvRoot ^^^ 1#64, r.1, r.2.1, r.2.2.1, r.2.2.2, countBv, dBv, lo.1)
  let w5 := (hi.2.1 &&& 0xFFFFFFFFFFFFFF00#64) ||| (dBv &&& 0xFF#64)
  { lo := lo, w4 := hi.1, w5 := w5 }

/-- 48-byte `goal_expr_hash` matching `expr_hash_to_digest48` in `zolean.rs`. -/
def computeGoalHash48 (H : Sponge64) (env : Env) (goalExpr : Expr) : Digest48 :=
  let eh := exprHash H env goalExpr
  let hi := H (domZoleanGoal ^^^ 1#64, eh.1, eh.2.1, eh.2.2.1, eh.2.2.2, 0#64, 0#64, 0#64)
  { lo := eh, w4 := hi.1, w5 := hi.2.1 }

/-- The leaf hashes of the inductive, constructor and recursor entries, in table order. -/
def inductiveLeaves (H : Sponge64) (entries : List ZoleanEnvEntry) : List Hash256 :=
  (entries.filter ZoleanEnvEntry.isInductiveSlice).map (ZoleanEnvEntry.leafHash H)

/-- First block of the chain: the number of leaves. -/
def indInitBlock (n : Nat) : Block64 :=
  (domIndDigest, 0#64, BitVec.ofNat 64 n, 0#64, 0#64, 0#64, 0#64, 0#64)

/-- First of the two blocks that absorb a leaf: the whole state and the leaf's first two words. -/
def indStepBlockA (acc leaf : Hash256) : Block64 :=
  (domIndDigest ^^^ 2#64, acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, leaf.1, leaf.2.1, 0#64)

/-- Second block: the whole intermediate state and the leaf's last two words. -/
def indStepBlockB (mid leaf : Hash256) : Block64 :=
  (domIndDigest ^^^ 3#64, mid.1, mid.2.1, mid.2.2.1, mid.2.2.2, leaf.2.2.1, leaf.2.2.2, 0#64)

/-- Absorb one leaf into the 256-bit state. A tag, a state and a leaf are nine words, so this takes two
blocks. -/
def indAbsorb (H : Sponge64) (acc leaf : Hash256) : Hash256 :=
  H (indStepBlockB (H (indStepBlockA acc leaf)) leaf)

/-- The blocks hashed while absorbing `leaves` from state `acc`. -/
def indChainBlocks (H : Sponge64) : Hash256 → List Hash256 → List Block64
  | _, [] => []
  | acc, leaf :: rest =>
      indStepBlockA acc leaf :: indStepBlockB (H (indStepBlockA acc leaf)) leaf ::
        indChainBlocks H (indAbsorb H acc leaf) rest

/-- The final 256-bit state of the chain over `leaves`. -/
def indChain (H : Sponge64) (leaves : List Hash256) : Hash256 :=
  leaves.foldl (indAbsorb H) (H (indInitBlock leaves.length))

/-- The blocks `indChain` hashes. -/
def indDigestBlocks (H : Sponge64) (leaves : List Hash256) : List Block64 :=
  indInitBlock leaves.length :: indChainBlocks H (H (indInitBlock leaves.length)) leaves

/-- 48-byte `trusted_inductives_digest` of the inductive, constructor and recursor headers and the
recursor rule schemas in `entries`. Its first 32 bytes are the whole final state of the chain. -/
def computeInductivesDigest48 (H : Sponge64) (entries : List ZoleanEnvEntry) : Digest48 :=
  let leaves := inductiveLeaves H entries
  let lo := indChain H leaves
  let hi := H (domIndDigest ^^^ 1#64, lo.1, lo.2.1, lo.2.2.1, lo.2.2.2,
    BitVec.ofNat 64 leaves.length, 0#64, 0#64)
  { lo := lo, w4 := hi.1, w5 := hi.2.1 }

private theorem indChainBlocks_append (H : Sponge64) (leaf : Hash256) :
    ∀ (l : List Hash256) (acc : Hash256),
      indChainBlocks H acc (l ++ [leaf]) =
        indChainBlocks H acc l ++
          [indStepBlockA (l.foldl (indAbsorb H) acc) leaf,
           indStepBlockB (H (indStepBlockA (l.foldl (indAbsorb H) acc) leaf)) leaf]
  | [], _ => rfl
  | x :: l, acc => by
      simp only [List.cons_append, indChainBlocks, List.foldl_cons]
      rw [indChainBlocks_append H leaf l]

/-- One absorption is injective in the state and the leaf when the four blocks do not collide. -/
theorem indAbsorb_inj_on {H : Sponge64} {Q : Block64 → Prop} (hInj : SpongeInjOn H Q)
    {a₁ a₂ x₁ x₂ : Hash256}
    (hA₁ : Q (indStepBlockA a₁ x₁)) (hB₁ : Q (indStepBlockB (H (indStepBlockA a₁ x₁)) x₁))
    (hA₂ : Q (indStepBlockA a₂ x₂)) (hB₂ : Q (indStepBlockB (H (indStepBlockA a₂ x₂)) x₂))
    (h : indAbsorb H a₁ x₁ = indAbsorb H a₂ x₂) : a₁ = a₂ ∧ x₁ = x₂ := by
  have hB := hInj _ _ hB₁ hB₂ h
  simp only [indStepBlockB, Prod.mk.injEq] at hB
  obtain ⟨-, m0, m1, m2, m3, l2, l3, -⟩ := hB
  have hA := hInj _ _ hA₁ hA₂ (Prod.ext m0 (Prod.ext m1 (Prod.ext m2 m3)))
  simp only [indStepBlockA, Prod.mk.injEq] at hA
  obtain ⟨-, s0, s1, s2, s3, l0, l1, -⟩ := hA
  exact ⟨Prod.ext s0 (Prod.ext s1 (Prod.ext s2 s3)), Prod.ext l0 (Prod.ext l1 (Prod.ext l2 l3))⟩

/-- An absorption never ends in an initial state when the blocks do not collide: their tags differ. -/
private theorem indAbsorb_ne_init {H : Sponge64} {Q : Block64 → Prop} (hInj : SpongeInjOn H Q)
    {a x : Hash256} {n : Nat} (hB : Q (indStepBlockB (H (indStepBlockA a x)) x))
    (hI : Q (indInitBlock n)) (h : indAbsorb H a x = H (indInitBlock n)) : False := by
  have hb := congrArg Prod.fst (hInj _ _ hB hI h)
  exact absurd hb (by simp only [indStepBlockB, indInitBlock, domIndDigest]; decide)

private theorem indChain_rev_inj {H : Sponge64} {Q : Block64 → Prop} (hInj : SpongeInjOn H Q)
    {n₁ n₂ : Nat} (hI₁ : Q (indInitBlock n₁)) (hI₂ : Q (indInitBlock n₂)) :
    ∀ r₁ r₂ : List Hash256,
      (∀ b ∈ indChainBlocks H (H (indInitBlock n₁)) r₁.reverse, Q b) →
      (∀ b ∈ indChainBlocks H (H (indInitBlock n₂)) r₂.reverse, Q b) →
      r₁.reverse.foldl (indAbsorb H) (H (indInitBlock n₁)) =
        r₂.reverse.foldl (indAbsorb H) (H (indInitBlock n₂)) →
      r₁ = r₂
  | [], [], _, _, _ => rfl
  | [], x :: r, _, h₂, h => by
      rw [List.reverse_cons, indChainBlocks_append] at h₂
      rw [List.reverse_cons, List.foldl_append] at h
      exact (indAbsorb_ne_init hInj (h₂ _ (by simp)) hI₁ h.symm).elim
  | x :: r, [], h₁, _, h => by
      rw [List.reverse_cons, indChainBlocks_append] at h₁
      rw [List.reverse_cons, List.foldl_append] at h
      exact (indAbsorb_ne_init hInj (h₁ _ (by simp)) hI₂ h).elim
  | x₁ :: r₁, x₂ :: r₂, h₁, h₂, h => by
      rw [List.reverse_cons, indChainBlocks_append] at h₁ h₂
      rw [List.reverse_cons, List.reverse_cons, List.foldl_append, List.foldl_append] at h
      obtain ⟨hs, hx⟩ := indAbsorb_inj_on hInj (h₁ _ (by simp)) (h₁ _ (by simp))
        (h₂ _ (by simp)) (h₂ _ (by simp)) h
      rw [hx, indChain_rev_inj hInj hI₁ hI₂ r₁ r₂
        (fun b hb => h₁ b (List.mem_append_left _ hb))
        (fun b hb => h₂ b (List.mem_append_left _ hb)) hs]

/-- **The inductives digest binds the leaves.** Two tables whose digests agree on the first 32 bytes have
the same inductive, constructor and recursor leaves in the same order, or two of the blocks hashed for
these two digests collide. -/
theorem computeInductivesDigest48_binding (H : Sponge64) (e₁ e₂ : List ZoleanEnvEntry)
    (h : (computeInductivesDigest48 H e₁).lo = (computeInductivesDigest48 H e₂).lo) :
    CollisionAmong H (fun b => b ∈ indDigestBlocks H (inductiveLeaves H e₁) ++
        indDigestBlocks H (inductiveLeaves H e₂)) ∨
      inductiveLeaves H e₁ = inductiveLeaves H e₂ := by
  rcases collisionAmong_or_injOn H (fun b => b ∈ indDigestBlocks H (inductiveLeaves H e₁) ++
      indDigestBlocks H (inductiveLeaves H e₂)) with hCol | hInj
  · exact Or.inl hCol
  · refine Or.inr (List.reverse_inj.mp (indChain_rev_inj hInj
      (n₁ := (inductiveLeaves H e₁).length) (n₂ := (inductiveLeaves H e₂).length)
      (by simp [indDigestBlocks]) (by simp [indDigestBlocks]) _ _ ?_ ?_ ?_))
    · intro b hb
      rw [List.reverse_reverse] at hb
      exact List.mem_append_left _ (List.mem_cons_of_mem _ hb)
    · intro b hb
      rw [List.reverse_reverse] at hb
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
    · rw [List.reverse_reverse, List.reverse_reverse]
      exact h

/-- Public `.zolean` verification statement triple validated by `CertValidator`. -/
structure ZoleanTargetTriple where
  envRoot                 : Digest48
  goalExprHash            : Digest48
  trustedInductivesDigest : Digest48
  deriving DecidableEq, Repr, Inhabited

/-! ## 2. Kernel-Checked Environment Replay & Recursor-Synthesis Provenance -/

/-- One declaration step replayed through the Lean 4 kernel checker (`PanZk.ZkLean.checkDecl`) or
the 3-constructor standard-axiom whitelist (`admitStdAxiom`). -/
inductive ValidatedDecl where
  | kernel (d : Decl) (cert : DeclCert)
  | stdAx (name : Nat) (ax : StdAxiomKind)
  deriving Repr

def replayValidatedDecls : Env → List ValidatedDecl → Option Env
  | env, [] => some env
  | env, .kernel d cert :: rest => do
      let env' ← checkDecl env d cert
      replayValidatedDecls env' rest
  | env, .stdAx name ax :: rest => do
      let env' ← admitStdAxiom env name ax
      replayValidatedDecls env' rest

/-- Every recursor constant in `env` was synthesized by `PanZk.ZkLean.synthBlock`
from a strict-positivity-checked `IndBlock` obeying the `smallOnlyOf` large-elimination guard. -/
def AllRecursorsSynthesized (env : Env) : Prop :=
  ∀ ci ∈ env.consts, ∀ ri : RecInfo, ci.kind = .recursor ri →
    ∃ preEnv blk cert entries,
      synthBlock preEnv blk cert = some entries ∧
      ci ∈ entries ∧
      ri.largeElim = !smallOnlyOf blk cert ∧
      (smallOnlyOf blk cert = true → ci.lparams = blk.lparams)

theorem allRecursorsSynthesized_empty : AllRecursorsSynthesized Env.empty :=
  fun _ h => nomatch h

theorem checkDecl_preserves_recursors (env env' : Env) (d : Decl) (c : DeclCert)
    (hRec : AllRecursorsSynthesized env)
    (hok : checkDecl env d c = some env') :
    AllRecursorsSynthesized env' := by
  cases d with
  | defn n lps ty v =>
    cases c with
    | val vc =>
      simp only [checkDecl] at hok
      split at hok
      · cases hok
        intro ci hci ri hk
        rcases List.mem_cons.mp hci with rfl | hOld
        · simp at hk
        · exact hRec ci hOld ri hk
      · contradiction
    | _ => simp [checkDecl] at hok
  | thm n lps ty v =>
    cases c with
    | val vc =>
      simp only [checkDecl] at hok
      split at hok
      · split at hok
        · cases hok
          intro ci hci ri hk
          rcases List.mem_cons.mp hci with rfl | hOld
          · simp at hk
          · exact hRec ci hOld ri hk
        · contradiction
      · contradiction
    | _ => simp [checkDecl] at hok
  | induct blk =>
    cases c with
    | ind ic =>
      obtain ⟨entries, hSynth, rfl, hGuard⟩ := checkDecl_induct env env' blk ic hok
      intro ci hci ri hk
      rcases List.mem_append.mp hci with hNew | hOld
      · obtain ⟨hLarge, hSmall⟩ := hGuard ci hNew ri hk
        exact ⟨env, blk, ic.synth, entries, hSynth, hNew, hLarge, hSmall⟩
      · exact hRec ci hOld ri hk
    | _ => simp [checkDecl] at hok
  | natLits nat z s =>
    cases c with
    | none =>
      simp only [checkDecl] at hok
      split at hok
      · cases hok; exact hRec
      · contradiction
    | _ => simp [checkDecl] at hok

theorem admitStdAxiom_preserves_recursors (env env' : Env) (name : Nat) (ax : StdAxiomKind)
    (hRec : AllRecursorsSynthesized env)
    (hok : admitStdAxiom env name ax = some env') :
    AllRecursorsSynthesized env' := by
  unfold admitStdAxiom at hok
  split at hok
  · contradiction
  · simp only [Option.some.injEq] at hok
    subst hok
    intro ci hci ri hk
    rcases List.mem_cons.mp hci with rfl | hOld
    · simp at hk
    · exact hRec ci hOld ri hk

theorem replayValidatedDecls_recursors :
    ∀ (decls : List ValidatedDecl) (env envFinal : Env),
      AllRecursorsSynthesized env →
      replayValidatedDecls env decls = some envFinal →
      AllRecursorsSynthesized envFinal
  | [], env, envFinal, hRec, hok => by
      simp only [replayValidatedDecls, Option.some.injEq] at hok
      subst hok; exact hRec
  | .kernel d cert :: rest, env, envFinal, hRec, hok => by
      simp only [replayValidatedDecls, Option.bind_eq_bind] at hok
      cases hStep : checkDecl env d cert with
      | none => simp [hStep] at hok
      | some env' =>
        simp only [hStep, Option.bind_some] at hok
        exact replayValidatedDecls_recursors rest env' envFinal
          (checkDecl_preserves_recursors env env' d cert hRec hStep) hok
  | .stdAx name ax :: rest, env, envFinal, hRec, hok => by
      simp only [replayValidatedDecls, Option.bind_eq_bind] at hok
      cases hStep : admitStdAxiom env name ax with
      | none => simp [hStep] at hok
      | some env' =>
        simp only [hStep, Option.bind_some] at hok
        exact replayValidatedDecls_recursors rest env' envFinal
          (admitStdAxiom_preserves_recursors env env' name ax hRec hStep) hok

/-! ## 3. Executable Holographic Entry Denotation & `.zolean` Target Validator -/

/-- Decidable 64-bit representation bound on universe levels. -/
def checkLevelBounded64 : Level → Bool
  | .zero => true
  | .succ u => checkLevelBounded64 u
  | .max a b | .imax a b => checkLevelBounded64 a && checkLevelBounded64 b
  | .param p => decide (p < 2 ^ 64)

theorem checkLevelBounded64_sound : ∀ l : Level, checkLevelBounded64 l = true → levelBounded64 l
  | .zero, _ => trivial
  | .succ u, h => checkLevelBounded64_sound u h
  | .max a b, h | .imax a b, h => by
      simp only [checkLevelBounded64, Bool.and_eq_true] at h
      exact ⟨checkLevelBounded64_sound a h.1, checkLevelBounded64_sound b h.2⟩
  | .param p, h => by
      simpa [checkLevelBounded64, levelBounded64] using h

/-- Decidable 64-bit representation bound on expressions (`exprBounded64`). -/
def checkExprBounded64 : Expr → Bool
  | .bvar i => decide (i < 2 ^ 64)
  | .fvar x => decide (x < 2 ^ 64)
  | .sort u => checkLevelBounded64 u
  | .const c us => decide (c < 2 ^ 64) && us.all checkLevelBounded64
  | .app f a | .lam f a | .forallE f a => checkExprBounded64 f && checkExprBounded64 a
  | .letE t v b => checkExprBounded64 t && checkExprBounded64 v && checkExprBounded64 b
  | .lit (.natVal n) => decide (n < 2 ^ 64)
  | .proj s idx x => decide (s < 2 ^ 64) && decide (idx < 2 ^ 64) && checkExprBounded64 x

theorem checkExprBounded64_sound : ∀ e : Expr, checkExprBounded64 e = true → exprBounded64 e
  | .bvar i, h => by simpa [checkExprBounded64, exprBounded64] using h
  | .fvar x, h => by simpa [checkExprBounded64, exprBounded64] using h
  | .sort u, h => checkLevelBounded64_sound u h
  | .const c us, h => by
      simp only [checkExprBounded64, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      exact ⟨h.1, fun u hu => checkLevelBounded64_sound u (h.2 u hu)⟩
  | .app f a, h | .lam f a, h | .forallE f a, h => by
      simp only [checkExprBounded64, Bool.and_eq_true] at h
      exact ⟨checkExprBounded64_sound f h.1, checkExprBounded64_sound a h.2⟩
  | .letE t v b, h => by
      simp only [checkExprBounded64, Bool.and_eq_true] at h
      exact ⟨checkExprBounded64_sound t h.1.1, checkExprBounded64_sound v h.1.2, checkExprBounded64_sound b h.2⟩
  | .lit (.natVal n), h => by simpa [checkExprBounded64, exprBounded64] using h
  | .proj s idx x, h => by
      simp only [checkExprBounded64, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, checkExprBounded64_sound x h.2⟩

/-- Expected `ZoleanDeclKind` for a kernel `ConstInfo` (never `.axiomDecl`). -/
def matchesDeclKind : ConstKind → ZoleanDeclKind → Bool
  | .defn _, .defn => true
  | .thm _, .defn | .thm _, .stdAxiom => true
  | .induct _, .inductiveTy => true
  | .ctor .., .ctor => true
  | .recursor _, .recursor => true
  | _, _ => false

/-- Optional closed universe-list witness for pre-instantiated polymorphic `ZoleanEnvEntry` rows,
plus opaque-subterm witness expressions. -/
inductive EntryWitness where
  | mono
  | instLevels (us : List Level)
  | opaqueExpr (e : Expr)
  deriving DecidableEq, Repr, Inhabited

/-- Compute the expected `rawHash` of a constant's kernel `Expr` under optional closed `us`
instantiation, matching `ZoleanEnvEntry::DeclTyping` / `DeclDelta` / `RecRuleSchema` in `zolean.rs`. -/
def expectedInstRawHash? (H : Sponge64) (env : Env) (lps : List Nat) (body : Expr)
    (numUs : Nat) : EntryWitness → Option Hash256
  | .mono =>
      if numUs == lps.length then some (exprHash H env body) else none
  | .instLevels us =>
      if us.length == lps.length && numUs == us.length &&
         us.all (fun l => l.params.isEmpty && checkLevelBounded64 l) then
        let instE := body.instLevels lps us
        let eh := exprHash H env instE
        if numUs == 0 then some eh else some (hashPair H (lvlListHash H us) eh)
      else none
  | .opaqueExpr _ => none

/-- Canonical `Nat.rec` definition body for `Nat.add : Nat → Nat → Nat`. -/
def natAddBody (natId succId recId : Nat) : Expr :=
  let natTy := Expr.const natId []
  .lam natTy (.lam natTy
    (.app (.app (.app (.app (.const recId [.succ .zero]) (.lam natTy natTy))
      (.bvar 1))
      (.lam natTy (.lam natTy (.app (.const succId []) (.bvar 0)))))
      (.bvar 0)))

/-- Canonical `Nat.rec` definition body for `Nat.mul : Nat → Nat → Nat`. -/
def natMulBody (natId zeroId addId recId : Nat) (comm : Bool) : Expr :=
  let natTy := Expr.const natId []
  let step := if comm then .app (.app (.const addId []) (.bvar 3)) (.bvar 0)
              else .app (.app (.const addId []) (.bvar 0)) (.bvar 3)
  .lam natTy (.lam natTy
    (.app (.app (.app (.app (.const recId [.succ .zero]) (.lam natTy natTy))
      (.const zeroId []))
      (.lam natTy (.lam natTy step)))
      (.bvar 0)))

/-- Check that `NatConfig` binds `(natId, zeroId, succId)` to `env.natIds` AND that `addId ≠ mulId`
are monomorphic kernel definitions of type `Nat → Nat → Nat` with the canonical `Nat.rec` bodies
for addition and multiplication. -/
def natArithConfigOk (env : Env) (natId zeroId succId addId mulId : Nat) : Bool :=
  (env.natIds == some (natId, zeroId, succId)) &&
  (addId != mulId) &&
  let natTy := Expr.const natId []
  let binNatTy := Expr.forallE natTy (Expr.forallE natTy natTy)
  env.consts.any fun ci =>
    match ci.kind with
    | .recursor ri =>
        (ri.ind == natId) && (ri.nparams == 0) && (ri.nindices == 0) &&
        (match env.find? addId, env.find? mulId with
         | some ⟨_, [], tyA, .defn bodyA⟩, some ⟨_, [], tyM, .defn bodyM⟩ =>
             (tyA == binNatTy) && (tyM == binNatTy) &&
             (bodyA == natAddBody natId succId ci.name) &&
             (bodyM == natMulBody natId zeroId addId ci.name false ||
              bodyM == natMulBody natId zeroId addId ci.name true)
         | _, _ => false)
    | _ => false

/-- Check that one `ZoleanEnvEntry` faithfully denotes a true declaration of the kernel-checked
`env : Env` (refusing every synthetic `.axiomDecl` entry). -/
def checkEntryDenotesEnv (H : Sponge64) (env : Env) (entry : ZoleanEnvEntry)
    (wit : EntryWitness) : Bool :=
  entry.isSyntheticAxiomFree &&
  match entry with
  | .declTyping constId numUs dk rh =>
      match env.find? constId with
      | some ci =>
          matchesDeclKind ci.kind dk &&
          (expectedInstRawHash? H env ci.lparams ci.type numUs wit == some rh)
      | none => false
  | .declDelta constId numUs rh =>
      match env.defnVal? constId with
      | some (lps, val) =>
          expectedInstRawHash? H env lps val numUs wit == some rh
      | none => false
  | .recRuleSchema recId ctorId numUs nBM nCA nKP nDP rrh =>
      match env.recInfo? recId with
      | some (lps, ri) =>
          match ri.rules.find? (fun rr => rr.ctor == ctorId) with
          | some rule =>
              (nBM == ri.nparams + ri.nmotives + ri.nminors + ri.nindices) &&
              (nCA == ri.nparams + rule.nfields) &&
              (nKP == ri.nparams + ri.nmotives + ri.nminors) &&
              (nDP == ri.nparams) &&
              (match wit with
               | .mono => (numUs == lps.length) && (exprHash H env rule.rhs == rrh)
               | .instLevels us =>
                   (us.length == lps.length) && (numUs == us.length) &&
                   us.all (fun l => l.params.isEmpty && checkLevelBounded64 l) &&
                   (exprHash H env (rule.rhs.instLevels lps us) == rrh)
               | .opaqueExpr _ => false)
          | none => false
      | none => false
  | .natConfig natId zeroId succId addId mulId =>
      natArithConfigOk env natId zeroId succId addId mulId
  | .opaqueSubterm summaryLo32 eh =>
      match wit with
      | .opaqueExpr subE =>
          checkExprBounded64 subE &&
          ((exprSummaryWord env subE &&& 0xFFFFFFFF#64) == (summaryLo32 &&& 0xFFFFFFFF#64)) &&
          (exprHash H env subE == eh)
      | _ => false

theorem checkEntryDenotesEnv_rejects_synthetic_axiom (H : Sponge64) (env : Env)
    (constId numUs : Nat) (rh : Hash256) (wit : EntryWitness) :
    checkEntryDenotesEnv H env (.declTyping constId numUs .axiomDecl rh) wit = false := rfl

/-- Check all `(entry, witness)` pairs against `env`. -/
def checkAllEntriesDenote (H : Sponge64) (env : Env)
    (entries : List ZoleanEnvEntry) (wits : List EntryWitness) : Bool :=
  (entries.length == wits.length) &&
  (entries.zip wits).all (fun ew => checkEntryDenotesEnv H env ew.1 ew.2)

/-- Check a `.zolean` target without trusting `zolean_export.rs`:
1. `replayValidatedDecls Env.empty decls = some env` (every inductive, recursor, definition, and
   whitelisted standard axiom passes the Lean kernel checker);
2. Every `ZoleanEnvEntry` in `entries` is synthetic-axiom-free and denotes a true declaration of `env`;
3. `goalExpr` is a closed, 64-bit-bounded proposition (`HasType ⟨env, []⟩ [] goalExpr (.sort u)`
   with `Level.isZero u = true`);
4. `(computeEnvRoot48 H entries, computeGoalHash48 H env goalExpr, computeInductivesDigest48 H entries)`
   equals `target : ZoleanTargetTriple`. -/
def validateZoleanTarget (H : Sponge64)
    (decls : List ValidatedDecl)
    (entries : List ZoleanEnvEntry)
    (wits : List EntryWitness)
    (goalExpr : Expr)
    (goalSortCert : TyCert)
    (target : ZoleanTargetTriple) : Bool :=
  match replayValidatedDecls Env.empty decls with
  | none => false
  | some env =>
      checkAllEntriesDenote H env entries wits &&
      closedTerm goalExpr &&
      checkExprBounded64 goalExpr &&
      (match checkSort ⟨env, []⟩ [] goalExpr goalSortCert with
       | some u => Level.isZero u
       | none => false) &&
      (computeEnvRoot48 H entries == target.envRoot) &&
      (computeGoalHash48 H env goalExpr == target.goalExprHash) &&
      (computeInductivesDigest48 H entries == target.trustedInductivesDigest)

/-- Check that a `.zolean` target states `SafetySpec artifactCode` (`Expr.app (.const safetySpecHead []) artifactCode`)
over a kernel-checked environment, and that the extracted software artifact `artifactCode` is a
closed constructor normal form (`isCtorNF env artifactCode = true`: no `β`-redex and no
unreduced definition). -/
def validateSupplyChainCert (H : Sponge64)
    (decls : List ValidatedDecl)
    (entries : List ZoleanEnvEntry)
    (wits : List EntryWitness)
    (safetySpecHead : Nat)
    (artifactCode : Expr)
    (goalSortCert : TyCert)
    (target : ZoleanTargetTriple) : Bool :=
  match replayValidatedDecls Env.empty decls with
  | none => false
  | some env =>
      isCtorNF env artifactCode &&
      validateZoleanTarget H decls entries wits
        (.app (.const safetySpecHead []) artifactCode) goalSortCert target

/-! ## 4. Soundness -/

/-- **Soundness of `validateZoleanTarget`.** Whenever `validateZoleanTarget` accepts `(decls, entries, wits, goalExpr, goalSortCert, target)`:
1. `replayValidatedDecls Env.empty decls = some env` where `AllRecursorsSynthesized env` holds
   (every recursor in `env` was kernel-synthesized by `synthBlock` and obeys `smallOnlyOf`);
2. Every holographic `entry ∈ entries` is free of synthetic axioms (`entry.isSyntheticAxiomFree = true`);
3. `goalExpr` is closed (`bvarRange = 0 ∧ hasFVar = false`), `exprBounded64 goalExpr`, and a
   well-typed proposition (`∃ u, Level.isZero u = true ∧ HasType ⟨env, []⟩ [] goalExpr (.sort u)`);
4. `target` is the `(envRoot, goalExprHash, trustedInductivesDigest)` triple of
   `(entries, env, goalExpr)`, and under trace-scoped `SpongeInjOn H Q` (on `exprHashBlocks H env goalExpr`
   and `exprHashBlocks H env anyExpr`), no bounded expression other than `goalExpr` has
   the hash `target.goalExprHash.lo`. -/
theorem validateZoleanTarget_sound (H : Sponge64)
    (decls : List ValidatedDecl)
    (entries : List ZoleanEnvEntry)
    (wits : List EntryWitness)
    (goalExpr : Expr)
    (goalSortCert : TyCert)
    (target : ZoleanTargetTriple)
    (hValid : validateZoleanTarget H decls entries wits goalExpr goalSortCert target = true) :
    ∃ env : Env,
      replayValidatedDecls Env.empty decls = some env ∧
      AllRecursorsSynthesized env ∧
      (∀ e ∈ entries, e.isSyntheticAxiomFree = true) ∧
      goalExpr.bvarRange = 0 ∧
      goalExpr.hasFVar = false ∧
      exprBounded64 goalExpr ∧
      (∃ u : Level, Level.isZero u = true ∧ HasType ⟨env, []⟩ [] goalExpr (.sort u)) ∧
      target.envRoot = computeEnvRoot48 H entries ∧
      target.goalExprHash = computeGoalHash48 H env goalExpr ∧
      target.trustedInductivesDigest = computeInductivesDigest48 H entries ∧
      (∀ {Q : Block64 → Prop}, SpongeInjOn H Q → ∀ (anyExpr : Expr),
        (∀ b ∈ exprHashBlocks H env goalExpr, Q b) →
        (∀ b ∈ exprHashBlocks H env anyExpr, Q b) →
        exprBounded64 anyExpr →
        exprHash H env anyExpr = target.goalExprHash.lo →
        anyExpr = goalExpr) := by
  unfold validateZoleanTarget at hValid
  cases hReplay : replayValidatedDecls Env.empty decls with
  | none => simp [hReplay] at hValid
  | some env =>
    simp only [hReplay, Bool.and_eq_true, beq_iff_eq] at hValid
    obtain ⟨⟨⟨⟨⟨⟨hEntries, hClosed⟩, hBounded⟩, hSort⟩, hER⟩, hGH⟩, hID⟩ := hValid
    have hRecs : AllRecursorsSynthesized env :=
      replayValidatedDecls_recursors decls Env.empty env allRecursorsSynthesized_empty hReplay
    have hNoAx : ∀ e ∈ entries, e.isSyntheticAxiomFree = true := by
      unfold checkAllEntriesDenote at hEntries
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hEntries
      intro e he
      obtain ⟨i, hiLt, rfl⟩ := List.getElem_of_mem he
      have hiW : i < wits.length := by rw [← hEntries.1]; exact hiLt
      have hMemZip : (entries[i], wits[i]) ∈ entries.zip wits := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hiLt, hiW⟩, by simp⟩
      have hOne := hEntries.2 _ hMemZip
      unfold checkEntryDenotesEnv at hOne
      simp only [Bool.and_eq_true] at hOne
      exact hOne.1
    simp only [closedTerm, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hClosed
    have hEB := checkExprBounded64_sound goalExpr hBounded
    have hProp : ∃ u : Level, Level.isZero u = true ∧ HasType ⟨env, []⟩ [] goalExpr (.sort u) := by
      cases hCS : checkSort ⟨env, []⟩ [] goalExpr goalSortCert with
      | none => simp [hCS] at hSort
      | some u =>
        simp only [hCS] at hSort
        exact ⟨u, hSort, checkSort_sound ⟨env, []⟩ [] goalExpr goalSortCert u hCS⟩
    refine ⟨env, rfl, hRecs, hNoAx, hClosed.1, hClosed.2, hEB, hProp,
      hER.symm, hGH.symm, hID.symm, ?_⟩
    intro Q hInj anyExpr hQG hQA hAB hLoEq
    rw [← hGH] at hLoEq
    dsimp only [computeGoalHash48] at hLoEq
    exact exprHash_inj_on hInj env hQA hQG hAB hEB hLoEq

/-- **Soundness of `validateSupplyChainCert`.** When `validateSupplyChainCert` accepts `(safetySpecHead, artifactCode, target)` and a `.zolean`
certificate proves `HasType ⟨env, []⟩ [] pf certGoal` for a bounded `certGoal` matching
`target.goalExprHash.lo`:
1. Either a **trace-scoped sponge collision** `CollisionAmong H Q` occurred over the explicit
   finite `exprHashBlocks` of `SafetySpec artifactCode` and `certGoal`, OR
2. `artifactCode` is closed (`bvarRange = 0 ∧ hasFVar = false`), in **closed constructor normal
   form** (`isCtorNF env artifactCode = true`), every recursor in `env` is kernel-synthesized,
   zero synthetic axioms exist in `entries`, AND **`HasType ⟨env, []⟩ [] pf (.app (.const safetySpecHead []) artifactCode)`** holds. -/
theorem validateSupplyChainCert_sound (H : Sponge64)
    (decls : List ValidatedDecl)
    (entries : List ZoleanEnvEntry)
    (wits : List EntryWitness)
    (safetySpecHead : Nat)
    (artifactCode : Expr)
    (goalSortCert : TyCert)
    (target : ZoleanTargetTriple)
    (hValid : validateSupplyChainCert H decls entries wits safetySpecHead artifactCode goalSortCert target = true) :
    ∃ env : Env,
      replayValidatedDecls Env.empty decls = some env ∧
      AllRecursorsSynthesized env ∧
      (∀ e ∈ entries, e.isSyntheticAxiomFree = true) ∧
      isCtorNF env artifactCode = true ∧
      artifactCode.bvarRange = 0 ∧
      artifactCode.hasFVar = false ∧
      (∀ (pf certGoal : Expr),
        exprBounded64 certGoal →
        exprHash H env certGoal = target.goalExprHash.lo →
        HasType ⟨env, []⟩ [] pf certGoal →
        let specExpr := Expr.app (.const safetySpecHead []) artifactCode
        let Q : Block64 → Prop := fun b =>
          b ∈ exprHashBlocks H env specExpr ++ exprHashBlocks H env certGoal
        CollisionAmong H Q ∨
          HasType ⟨env, []⟩ [] pf (.app (.const safetySpecHead []) artifactCode)) := by
  unfold validateSupplyChainCert at hValid
  cases hReplay : replayValidatedDecls Env.empty decls with
  | none => simp [hReplay] at hValid
  | some env =>
    simp only [hReplay, Bool.and_eq_true] at hValid
    obtain ⟨hNF, hTargetOk⟩ := hValid
    obtain ⟨env2, hRep2, hRecs, hNoAx, _, _, _, _, _, _, _, hGoalUnique⟩ :=
      validateZoleanTarget_sound H decls entries wits
        (.app (.const safetySpecHead []) artifactCode) goalSortCert target hTargetOk
    rw [hReplay] at hRep2
    injection hRep2 with hEnvEq
    subst hEnvEq
    obtain ⟨hCodeBvar0, hCodeNoFVar, _⟩ := isCtorNF_closed env artifactCode hNF
    refine ⟨env, rfl, hRecs, hNoAx, hNF, hCodeBvar0, hCodeNoFVar, ?_⟩
    intro pf certGoal hCertB hCertHash hTyped
    let specExpr := Expr.app (.const safetySpecHead []) artifactCode
    let Q : Block64 → Prop := fun b =>
      b ∈ exprHashBlocks H env specExpr ++ exprHashBlocks H env certGoal
    rcases collisionAmong_or_injOn H Q with hColl | hInj
    · exact Or.inl hColl
    · have hEq := hGoalUnique hInj certGoal
        (fun b hb => List.mem_append_left _ hb)
        (fun b hb => List.mem_append_right _ hb)
        hCertB hCertHash
      subst hEq
      exact Or.inr hTyped

/-- Any holographic environment table containing an unchecked synthetic `ZoleanDeclKind.axiomDecl`
entry is unconditionally rejected by `validateZoleanTarget`. -/
theorem tooth_synthetic_axiom_entry_rejected (H : Sponge64)
    (decls : List ValidatedDecl)
    (pre post : List ZoleanEnvEntry)
    (constId numUs : Nat) (rh : Hash256)
    (wits : List EntryWitness)
    (goalExpr : Expr)
    (goalSortCert : TyCert)
    (target : ZoleanTargetTriple) :
    validateZoleanTarget H decls
      (pre ++ [ZoleanEnvEntry.declTyping constId numUs .axiomDecl rh] ++ post)
      wits goalExpr goalSortCert target = false := by
  by_cases hOk : validateZoleanTarget H decls
      (pre ++ [ZoleanEnvEntry.declTyping constId numUs .axiomDecl rh] ++ post)
      wits goalExpr goalSortCert target = true
  · obtain ⟨_, _, _, hNoAx, _⟩ := validateZoleanTarget_sound H decls _ wits goalExpr goalSortCert target hOk
    have hMem : ZoleanEnvEntry.declTyping constId numUs .axiomDecl rh ∈
        pre ++ [ZoleanEnvEntry.declTyping constId numUs .axiomDecl rh] ++ post := by simp
    have hBad := hNoAx _ hMem
    simp [ZoleanEnvEntry.isSyntheticAxiomFree] at hBad
  · exact Bool.eq_false_iff.mpr hOk

/-- An extracted software artifact containing an unreduced `β`-redex `(fun x => x) e` is
unconditionally rejected by `validateSupplyChainCert`. -/
theorem tooth_unnormalized_supply_chain_code_rejected (H : Sponge64)
    (decls : List ValidatedDecl)
    (entries : List ZoleanEnvEntry)
    (wits : List EntryWitness)
    (safetySpecHead : Nat)
    (ty e : Expr)
    (goalSortCert : TyCert)
    (target : ZoleanTargetTriple) :
    validateSupplyChainCert H decls entries wits safetySpecHead
      (.app (.lam ty (.bvar 0)) e) goalSortCert target = false := by
  unfold validateSupplyChainCert
  cases replayValidatedDecls Env.empty decls with
  | none => rfl
  | some env =>
    dsimp only
    rw [tooth_unnormalized_code_reflect_rejected env ty e]
    rfl

/-- Any `.zolean` target whose `goalExprHash` differs from `computeGoalHash48 H env goalExpr` is
unconditionally rejected by `validateZoleanTarget`. -/
theorem tooth_mismatched_goal_hash_rejected (H : Sponge64)
    (decls : List ValidatedDecl)
    (env : Env)
    (hReplay : replayValidatedDecls Env.empty decls = some env)
    (entries : List ZoleanEnvEntry)
    (wits : List EntryWitness)
    (goalExpr : Expr)
    (goalSortCert : TyCert)
    (target : ZoleanTargetTriple)
    (hMismatch : target.goalExprHash ≠ computeGoalHash48 H env goalExpr) :
    validateZoleanTarget H decls entries wits goalExpr goalSortCert target = false := by
  by_cases hOk : validateZoleanTarget H decls entries wits goalExpr goalSortCert target = true
  · obtain ⟨env2, hRep2, _, _, _, _, _, _, _, hGH, _⟩ :=
      validateZoleanTarget_sound H decls entries wits goalExpr goalSortCert target hOk
    rw [hReplay] at hRep2
    injection hRep2 with hEq
    subst hEq
    exact absurd hGH hMismatch
  · exact Bool.eq_false_iff.mpr hOk

/-- Any `NatConfig` entry aliasing `addId = mulId` (such as `NatConfig { addId := Nat.mul, mulId := Nat.mul }`)
is unconditionally rejected by `checkEntryDenotesEnv` and `validateZoleanTarget`. -/
theorem tooth_bad_natConfig_add_mul_rejected (H : Sponge64)
    (decls : List ValidatedDecl)
    (pre post : List ZoleanEnvEntry)
    (natId zeroId succId opId : Nat)
    (wits : List EntryWitness)
    (goalExpr : Expr)
    (goalSortCert : TyCert)
    (target : ZoleanTargetTriple) :
    validateZoleanTarget H decls
      (pre ++ [ZoleanEnvEntry.natConfig natId zeroId succId opId opId] ++ post)
      wits goalExpr goalSortCert target = false := by
  by_cases hOk : validateZoleanTarget H decls
      (pre ++ [ZoleanEnvEntry.natConfig natId zeroId succId opId opId] ++ post)
      wits goalExpr goalSortCert target = true
  · unfold validateZoleanTarget at hOk
    cases hRep : replayValidatedDecls Env.empty decls with
    | none => simp [hRep] at hOk
    | some env =>
        rw [hRep] at hOk
        simp only [Bool.and_eq_true] at hOk
        have hDen := hOk.1.1.1.1.1.1
        unfold checkAllEntriesDenote at hDen
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hDen
        obtain ⟨hlen, hall⟩ := hDen
        have hIdx : pre.length < (pre ++ [ZoleanEnvEntry.natConfig natId zeroId succId opId opId] ++ post).length := by
          simp
        have hMemZip : (ZoleanEnvEntry.natConfig natId zeroId succId opId opId,
            wits[pre.length]'(by omega)) ∈
            (pre ++ [ZoleanEnvEntry.natConfig natId zeroId succId opId opId] ++ post).zip wits := by
          have hget : ((pre ++ [ZoleanEnvEntry.natConfig natId zeroId succId opId opId] ++ post).zip wits)[pre.length]'(by
              simp [List.length_zip]; omega) =
              (ZoleanEnvEntry.natConfig natId zeroId succId opId opId, wits[pre.length]'(by omega)) := by
            simp [List.getElem_zip, List.getElem_append]
          rw [← hget]
          exact List.getElem_mem _
        have hBad := hall _ hMemZip
        simp [checkEntryDenotesEnv, ZoleanEnvEntry.isSyntheticAxiomFree, natArithConfigOk] at hBad
  · exact Bool.eq_false_iff.mpr hOk

end PanZk.ZkLean.CertValidator

#assert_std_axioms
  PanZk.ZkLean.CertValidator.buildMerkleSubtree_getLeaf
  PanZk.ZkLean.CertValidator.computeInductivesDigest48_binding
  PanZk.ZkLean.CertValidator.replayValidatedDecls_recursors
  PanZk.ZkLean.CertValidator.checkExprBounded64_sound
  PanZk.ZkLean.CertValidator.validateZoleanTarget_sound
  PanZk.ZkLean.CertValidator.validateSupplyChainCert_sound
  PanZk.ZkLean.CertValidator.tooth_synthetic_axiom_entry_rejected
  PanZk.ZkLean.CertValidator.tooth_unnormalized_supply_chain_code_rejected
  PanZk.ZkLean.CertValidator.tooth_mismatched_goal_hash_rejected
  PanZk.ZkLean.CertValidator.tooth_bad_natConfig_add_mul_rejected
