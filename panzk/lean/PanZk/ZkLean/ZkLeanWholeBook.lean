import PanZk.ZkLean.ZkLeanFacts

/-!
# `PanZk.ZkLean.ZkLeanWholeBook`: whole-book soundness of `zkLeanSemBook`

`zkLeanSemBook_regions_sound`: an accepting run of the CIC book on a certificate without ports, whose
header carries the root of an environment tree and the hash of a goal, gives a closed term of the goal
in the typing judgment over that environment, `Prop`, `Type` and `Type 1` being the only sorts it types
(`LowTyped`), and settles the root of that environment, goal and
mode; or it exhibits one of three events among the blocks that the run and the statement hash:

* two of them collide;
* one of them hashes to zero, the leaf of an empty Merkle slot;
* one of them hashes to the first two words of an expression node's block (`NodeWordPreimageAmong`,
  96 bits), which would let an uninstantiated body pass for a pair of a level list and a body.

The statement is an environment and a goal behind two hashes. `EnvStatement` says that the header's root
commits a tree of entries that hold of `env` (`EnvEntry.Holds`): a constant's type, a definition's
value, a recursor's rule, a closed subterm, or the `Nat` constants with an addition and a
multiplication that compute on literals (`NatOpOk`). `stmt` is the finite list of blocks hashed in
forming the two hashes. Certificates with import ports prove something else (the goal from
hypotheses) and are outside it.

`zkLeanSemBook_built_env_sound` is the form a receiver uses: `EnvStatement` is replaced by the entries' claims about
`env` (`EnvEntry.Says`, which mentions no hash) and an equation between the header's root and the one computed from
the entries (`envStatementRoot`).

`zkLeanSemBook_reflect_sound` is the same for a run entered at `R_15`: the goal is then the constant that the header names
applied to closed constructor normal forms with the hashes that the header names. `zkLeanSemBook_reflect_built_sound` is the
receiver's form: it computes the goal hash from a constant and one digest for each argument (`reflGoalHash`), looks at nothing
else of the header, and learns that a goal of this constant and of normal forms with these digests holds.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192

/-! ## The statement -/

/-- The block of the environment root's first half: depth, entry count and Merkle root. -/
def envRootBlock (d : Nat) (count : BitVec 64) (root : Hash256) : Block64 :=
  (domEnvRoot, BitVec.ofNat 64 d, count, root.1, root.2.1, root.2.2.1, root.2.2.2, 0#64)

/-- The three events that an accepting run of a false statement would exhibit among `Q`. -/
def HashEvent (H : Sponge64) (Q : Block64 → Prop) : Prop :=
  CollisionAmong H Q ∨ ZeroPreimageAmong H Q ∨ NodeWordPreimageAmong H Q

/-- The environment a header is stated for: a tree over entries that hold of `env`, whose root, depth and
count the first four words `er` of the header commit to. `P` holds of every block hashed on the way
from the entries' expressions to `er`. -/
structure EnvStatement (H : Sponge64) (P : Block64 → Prop) (env : Env) {d : Nat} (tree : MerkleTree H d)
    (entries : List EnvEntry) (count : BitVec 64) (er : Hash256) : Prop where
  depth : d < 30
  commits : EnvTreeCommits H tree entries
  ok : ∀ en ∈ entries, en.Ok H P env
  treeBlocks : ∀ x ∈ merkleTreeBlocks tree, P x
  rootBlock : P (envRootBlock d count tree.root)
  root : er = H (envRootBlock d count tree.root)

theorem EnvStatement.mono {H : Sponge64} {P P' : Block64 → Prop} (hs : ∀ x, P x → P' x) {env : Env} {d : Nat}
    {tree : MerkleTree H d} {entries : List EnvEntry} {count : BitVec 64} {er : Hash256}
    (h : EnvStatement H P env tree entries count er) : EnvStatement H P' env tree entries count er :=
  ⟨h.depth, h.commits, fun en he => (h.ok en he).mono hs, fun x hx => hs x (h.treeBlocks x hx), hs _ h.rootBlock, h.root⟩

/-- The tree that a publisher of `entries` commits to. -/
def envStatementTree (H : Sponge64) (env₀ : Env) (d : Nat) (entries : List EnvEntry) : MerkleTree H d :=
  buildEnvTree H d (entries.map (EnvEntry.canon H env₀))

/-- The environment root: the first four words of a header for `entries`. -/
def envStatementRoot (H : Sponge64) (env₀ : Env) (d : Nat) (entries : List EnvEntry) (count : BitVec 64) : Hash256 :=
  H (envRootBlock d count (envStatementTree H env₀ d entries).root)

/-- Every block hashed from the entries' expressions to the environment root. -/
def envStatementBlocks (H : Sponge64) (env₀ : Env) (d : Nat) (entries : List EnvEntry) (count : BitVec 64) :
    List Block64 :=
  envRootBlock d count (envStatementTree H env₀ d entries).root ::
    (merkleTreeBlocks (envStatementTree H env₀ d entries) ++ entries.flatMap (EnvEntry.blocks H env₀))

/-- **The root built from entries that are true of `env` states `env`.** -/
theorem envStatement_built (H : Sponge64) (env₀ : Env) {env : Env} {d : Nat} (hd : d < 30) {entries : List EnvEntry}
    (hsays : ∀ en ∈ entries, en.Says env) (count : BitVec 64) :
    EnvStatement H (· ∈ envStatementBlocks H env₀ d entries count) env (envStatementTree H env₀ d entries)
      (entries.map (EnvEntry.canon H env₀)) count (envStatementRoot H env₀ d entries count) where
  depth := hd
  commits := buildEnvTree_commits H d _
  ok := fun en hen => by
    obtain ⟨en₀, h₀, rfl⟩ := List.mem_map.mp hen
    exact (EnvEntry.canon_ok H env₀ (hsays en₀ h₀)).mono fun x hx =>
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨en₀, h₀, hx⟩))
  treeBlocks := fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  rootBlock := List.mem_cons_self
  root := rfl

section Assembly
variable {H : Sponge64} {Q : Block64 → Prop} {env : Env} {entries : List EnvEntry} {mem : Heap}

/-- **An accepted root gives `RunFacts`**, unless one of the three events occurred. -/
theorem runFacts_of_root {d : Nat} {tree : MerkleTree H d} {count : BitVec 64} {hdr mode ret : BitVec 64}
    (hE : EnvStatement H Q env tree entries count (readHash4 mem hdr))
    (hClosed : nPort mem (hdrBundle mem hdr) = 0#64) (hR : RootSpec H Q (Ran H Q mem) mem hdr mode ret)
    (hInj : SpongeInjOn H Q) (hZ : ¬ ZeroPreimageAmong H Q) (hN : ¬ NodeWordPreimageAmong H Q) :
    RunFacts H Q env entries mem (hdrBundle mem hdr) ∧ NatOk env mem (hdrBundle mem hdr) ∧
      (mem (hdrBundle mem hdr + 10#64)).1 &&& 0xFF#64 = BitVec.ofNat 64 d := by
  have hd64 : d < 2 ^ 64 := Nat.lt_trans hE.depth (by decide)
  have hblk := hInj _ _ hR.envQ hE.rootBlock (hR.envH.symm.trans hE.root)
  obtain ⟨_, hdep, _, r0, r1, r2, r3, _⟩ := block64_eq hblk
  have hroot : readHash4 mem (hdrBundle mem hdr) = tree.root := hash256_of_words r0 r1 r2 r3
  have hdw : (mem (hdrBundle mem hdr + 10#64)).1 &&& 0xFF#64 = BitVec.ofNat 64 d := hdep
  have hdn : ((mem (hdrBundle mem hdr + 10#64)).1 &&& 0xFF#64).toNat = d := by
    rw [hdw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
  have hLeaf : ∀ x, EnvLeaf H Q (Ran H Q mem) mem (hdrBundle mem hdr) x → ∃ en ∈ entries, en.block H = some x := by
    intro x hx
    rcases envLeaf_entry hInj hE.commits hE.treeBlocks (fun en he => (hE.ok en he).2) hdn hroot (fun _ _ _ hc => ran_open hc) hx with h | h
    · exact absurd h hZ
    · exact h
  refine ⟨⟨hInj, hN, hZ, lvlTable_ok hR.lvls, exprTable_ok hR.exprs, hE.ok, hLeaf, hR.noPorts hClosed⟩, fun hnz => ?_, hdw⟩
  obtain ⟨en, hmem, hb⟩ := hLeaf _ (hR.nat hnz)
  have hok := (hE.ok en hmem).1
  cases en with
  | nat n z s a m =>
    simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨_, _, h1, h2, h3, h4, h5, _⟩ := hb
    obtain ⟨b1, b2, b3, b4, b5, hid, ha, hm⟩ := hok
    have un : ∀ {k : Nat} {w : BitVec 64}, k < 2 ^ 64 → BitVec.ofNat 64 k = w → w.toNat = k := by
      intro k w hk hw; rw [← hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
    rw [un b1 h1, un b2 h2, un b3 h3, un b4 h4, un b5 h5]
    exact ⟨hid, ha, hm⟩
  | pad => simp [EnvEntry.block] at hb
  | typing => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
  | delta => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
  | schema => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
  | sub => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)

/-- **An accepted root types its goal**: the expression whose hash is in the header is the type of a
closed term. -/
theorem goal_of_root {hdr mode ret : BitVec 64} (F : RunFacts H Q env entries mem (hdrBundle mem hdr))
    (hNat : NatOk env mem (hdrBundle mem hdr)) (hR : RootSpec H Q (Ran H Q mem) mem hdr mode ret) :
    ∃ pf goal, HashOf H Q goal (readHash4 mem (hdr + 4#64)) ∧ LowTyped ⟨env, []⟩ [] pf goal := by
  have hcuts := cuts_derived hR.cuts
  have hsound := facts_sound F hR.small hNat hcuts
  obtain ⟨p, e, hp, hcls, hg, he, hh⟩ := hR.goal
  have hblt : (hdrBundle mem hdr).toNat < 2 ^ 32 := by
    have := congrArg BitVec.toNat hR.small
    change ((hdrBundle mem hdr) >>> 32).toNat = 0 at this
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    omega
  have hprem := ran_premise hp
  have u1 : lo32 (packW (hdrBundle mem hdr) emptyCtxSentinel) = hdrBundle mem hdr :=
    (pack32_unpack _ _).1.trans (lo32_of_lt hblt)
  unfold PremiseSpec at hprem
  rw [u1] at hprem
  have hinv : FactInv env entries mem (hdrBundle mem hdr) (readHash4 mem p) := by
    rcases hprem.2 with ⟨hreg, hcall, _⟩ | ⟨hi, hret, _⟩
    · exact hsound _ _ rfl ⟨_, _, _, hreg, hcall, rfl⟩
    · refine hsound _ _ rfl ?_
      have := hcuts _ hi
      rwa [← hret] at this
  have hden := hinv.other (by rw [hcls]; decide) (by rw [hcls]; decide)
  have ht := hden.typing hcls
  have hctx : ctxAt (exprOf entries mem (hdrBundle mem hdr)) mem (hdrBundle mem hdr) (factG (readHash4 mem p)).toNat = [] := by
    rw [hg]; exact ctxAt_empty _
  rw [hctx] at ht
  obtain ⟨_, _, _, hd⟩ := F.expr (hi32_bound _) he
  exact ⟨_, _, hh ▸ hd.hash, ht⟩

end Assembly

/-! ## The theorems -/

/-- **Whole-book soundness of the CIC book.** See the module header. -/
theorem zkLeanSemBook_regions_sound (H : Sponge64) (mem : Heap) (rec : SRec) (hsem : BookSem zkLeanSemBook mem (SemSponge H) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64)
    (env : Env) {d : Nat} (tree : MerkleTree H d) (entries : List EnvEntry) (count : BitVec 64)
    (stmt : List Block64) (hEnv : EnvStatement H (· ∈ stmt) env tree entries count (readHash4 mem rec.arg0))
    (goalExpr : Expr) (hGoal : HashOf H (· ∈ stmt) goalExpr (readHash4 mem (rec.arg0 + 4#64)))
    (hClosed : nPort mem (hdrBundle mem rec.arg0) = 0#64) :
    ∃ traceBlocks : List Block64, (∀ x ∈ traceBlocks, TraceQueriedSponge zkLeanSemBook mem H x rec) ∧
      (HashEvent H (fun x => x ∈ traceBlocks ∨ x ∈ stmt) ∨
        ((∃ pf : Expr, LowTyped ⟨env, []⟩ [] pf goalExpr) ∧
          readHash4 mem rec.ret = zlSettledRoot H (H (envRootBlock d count tree.root)) (mem (rec.arg0 + 2#64)).1
            (mem (rec.arg0 + 2#64)).2 (BitVec.ofNat 64 d) (readHash4 mem (rec.arg0 + 4#64)) (mem (rec.arg0 + 6#64)).1
            (mem (rec.arg0 + 6#64)).2 rec.arg1)) := by
  obtain ⟨blocks, hqd, hscoped⟩ := bookSem_extract_spongeQueries hsem
  refine ⟨blocks, hqd, ?_⟩
  let Q : Block64 → Prop := fun x => x ∈ blocks ∨ x ∈ stmt
  have hran : Ran H Q mem rec := bookSem_mono_sponge (fun w hw => by
    rcases w with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | ⟨i4, _ | ⟨i5, _ | ⟨i6, _ | ⟨i7, _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try exact hw.elim
    cases rest with
    | cons _ _ => exact hw.elim
    | nil => exact ⟨Or.inl hw.1, hw.2⟩) hscoped
  have hcall := ran_called hran hok
  rw [hentry] at hcall
  have hR : RootSpec H Q (Ran H Q mem) mem rec.arg0 rec.arg1 rec.ret :=
    ran_region (k := 0) rfl (by decide) (Spec := fun a0 a1 ret => RootSpec H Q (Ran H Q mem) mem a0 a1 ret)
      (zlRootSrc_eval_sound H Q mem _) hcall
  have hSQ : ∀ x ∈ stmt, Q x := fun _ h => Or.inr h
  rcases collisionAmong_or_injOn H Q with hC | hInj
  · exact Or.inl (Or.inl hC)
  by_cases hZ : ZeroPreimageAmong H Q
  · exact Or.inl (Or.inr (Or.inl hZ))
  by_cases hN : NodeWordPreimageAmong H Q
  · exact Or.inl (Or.inr (Or.inr hN))
  refine Or.inr ?_
  obtain ⟨F, hNat, hdw⟩ := runFacts_of_root (hEnv.mono fun _ h => Or.inr h) hClosed hR hInj hZ hN
  obtain ⟨pf, goal, hhash, ht⟩ := goal_of_root F hNat hR
  have hge := hhash.inj hInj (hGoal.mono fun _ h => Or.inr h)
  refine ⟨⟨pf, hge ▸ ht⟩, ?_⟩
  have hs := hR.settled hClosed
  rw [hdw, hEnv.root] at hs
  exact hs

/-- **Whole-book soundness at `R_15`**: an accepting run that reflects its goal proves `former a₁ … aₙ`, for the constant
and the number of arguments in the header at `rec.arg0`, and each argument is a closed constructor normal form of the
environment with the hash that the header has for its position. -/
theorem zkLeanSemBook_reflect_sound (H : Sponge64) (mem : Heap) (rec : SRec) (hsem : BookSem zkLeanSemBook mem (SemSponge H) rec)
    (hentry : rec.region = 15#64) (hok : rec.status = 0#64)
    (env : Env) {d : Nat} (tree : MerkleTree H d) (entries : List EnvEntry) (count : BitVec 64)
    (stmt : List Block64) (hEnv : EnvStatement H (· ∈ stmt) env tree entries count (readHash4 mem (mem rec.arg0).1))
    (hClosed : nPort mem (reflBundle mem rec.arg0) = 0#64) :
    ∃ traceBlocks : List Block64, (∀ x ∈ traceBlocks, TraceQueriedSponge zkLeanSemBook mem H x rec) ∧
      (HashEvent H (fun x => x ∈ traceBlocks ∨ x ∈ stmt) ∨
        ∃ args : List Expr, args.length = reflArity mem rec.arg0 ∧
          HashOf H (fun x => x ∈ traceBlocks ∨ x ∈ stmt) (Expr.mkApps (.const (reflFormer mem rec.arg0) []) args)
            (readHash4 mem ((mem rec.arg0).1 + 4#64)) ∧
          (∀ i (hi : i < args.length), isCtorNF env args[i] = true ∧
            HashOf H (fun x => x ∈ traceBlocks ∨ x ∈ stmt) args[i] (reflArg mem rec.arg0 i)) ∧
          ∃ pf : Expr, LowTyped ⟨env, []⟩ [] pf (Expr.mkApps (.const (reflFormer mem rec.arg0) []) args)) := by
  obtain ⟨blocks, hqd, hscoped⟩ := bookSem_extract_spongeQueries hsem
  refine ⟨blocks, hqd, ?_⟩
  let Q : Block64 → Prop := fun x => x ∈ blocks ∨ x ∈ stmt
  have hran : Ran H Q mem rec := bookSem_mono_sponge (fun w hw => by
    rcases w with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | ⟨i4, _ | ⟨i5, _ | ⟨i6, _ | ⟨i7, _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try exact hw.elim
    cases rest with
    | cons _ _ => exact hw.elim
    | nil => exact ⟨Or.inl hw.1, hw.2⟩) hscoped
  have hcall := ran_called hran hok
  rw [hentry] at hcall
  have hS := ran_reflect hcall
  have hR : RootSpec H Q (Ran H Q mem) mem (mem rec.arg0).1 1#64 rec.ret :=
    ran_region (k := 0) rfl (by decide) (Spec := fun a0 a1 ret => RootSpec H Q (Ran H Q mem) mem a0 a1 ret)
      (zlRootSrc_eval_sound H Q mem _) hS.root
  rcases collisionAmong_or_injOn H Q with hC | hInj
  · exact Or.inl (Or.inl hC)
  by_cases hZ : ZeroPreimageAmong H Q
  · exact Or.inl (Or.inr (Or.inl hZ))
  by_cases hN : NodeWordPreimageAmong H Q
  · exact Or.inl (Or.inr (Or.inr hN))
  refine Or.inr ?_
  obtain ⟨F, hNat, _⟩ := runFacts_of_root (hEnv.mono fun _ h => Or.inr h) hClosed hR hInj hZ hN
  obtain ⟨pf, goal, hhash, ht⟩ := goal_of_root F hNat hR
  obtain ⟨args, h1, h2, h3, _⟩ :=
    reflect_sound hInj F.envLeaf F.lvls F.exprs (fun _ _ _ hc => ran_openEntry hc) ⟨goal, hhash⟩ hS
  exact ⟨args, h1, h2, h3, pf, hhash.inj hInj h2 ▸ ht⟩

/-- **Whole-book soundness at `R_15` for a goal the receiver names by digests.** The receiver has entries that are true of
`env`, a constant `former` and one digest for each argument. It computes the environment root from the entries and the goal
hash from the constant and the digests, and finds both in the certificate's header. An accepted closed run then gives closed
constructor normal forms `a₁ … aₙ` of `env` with these digests and a closed term of `former a₁ … aₙ`, or one of the three
events among the blocks of the run and of that computation. The receiver has no argument in hand, and the reflection header
is not in the statement: the run's own is one for this goal, or it is one of the events. -/
theorem zkLeanSemBook_reflect_built_sound (H : Sponge64) (mem : Heap) (rec : SRec)
    (hsem : BookSem zkLeanSemBook mem (SemSponge H) rec) (hentry : rec.region = 15#64) (hok : rec.status = 0#64)
    (env env₀ : Env) (d : Nat) (hd : d < 30) (entries : List EnvEntry) (hsays : ∀ en ∈ entries, en.Says env)
    (count : BitVec 64) (hRoot : readHash4 mem (mem rec.arg0).1 = envStatementRoot H env₀ d entries count)
    (former : Nat) (hformer : former < 2 ^ 64) (digests : List Hash256)
    (hGoal : readHash4 mem ((mem rec.arg0).1 + 4#64) = reflGoalHash H former digests)
    (hClosed : nPort mem (reflBundle mem rec.arg0) = 0#64) :
    ∃ traceBlocks : List Block64, (∀ x ∈ traceBlocks, TraceQueriedSponge zkLeanSemBook mem H x rec) ∧
      (HashEvent H (fun x => x ∈ traceBlocks ∨
          x ∈ envStatementBlocks H env₀ d entries count ++ reflGoalBlocks H former digests) ∨
        ∃ args : List Expr, args.length = digests.length ∧
          (∀ i (hi : i < args.length) (hd : i < digests.length), isCtorNF env args[i] = true ∧
            HashOf H (fun x => x ∈ traceBlocks ∨
              x ∈ envStatementBlocks H env₀ d entries count ++ reflGoalBlocks H former digests) args[i] digests[i]) ∧
          ∃ pf : Expr, LowTyped ⟨env, []⟩ [] pf (Expr.mkApps (.const former []) args)) := by
  have hE := (envStatement_built H env₀ hd hsays count).mono fun x hx =>
    List.mem_append_left (reflGoalBlocks H former digests) hx
  rw [← hRoot] at hE
  obtain ⟨blocks, hqd, h⟩ := zkLeanSemBook_reflect_sound H mem rec hsem hentry hok env _ _ count _ hE hClosed
  refine ⟨blocks, hqd, ?_⟩
  rcases h with h | ⟨args, _, hhash, hargs, ht⟩
  · exact Or.inl h
  rcases collisionAmong_or_injOn H (fun x => x ∈ blocks ∨
      x ∈ envStatementBlocks H env₀ d entries count ++ reflGoalBlocks H former digests) with hC | hInj
  · exact Or.inl (Or.inl hC)
  rw [hGoal] at hhash
  obtain ⟨hf, hlen, hds⟩ := spine_of_goalHash hInj hformer (fun b hb => Or.inr (List.mem_append_right _ hb)) hhash
  rw [hf] at ht
  exact Or.inr ⟨args, hlen, fun i hi hd => ⟨(hargs i hi).1, hds i hi hd⟩, ht⟩

/-- **Whole-book soundness for a statement the receiver builds.** The receiver has entries that are true of `env` and a
goal, computes the environment root and the goal hash from them, and finds both in the header. An accepted closed run then
gives a closed term of the goal over `env`, or one of the three events among the blocks of the run and of that
computation. `env₀` and `env₁` decide the constructor bits of the hashed summary words, and nothing is asked of them. -/
theorem zkLeanSemBook_built_env_sound (H : Sponge64) (mem : Heap) (rec : SRec)
    (hsem : BookSem zkLeanSemBook mem (SemSponge H) rec) (hentry : rec.region = 0#64) (hok : rec.status = 0#64)
    (env env₀ env₁ : Env) (d : Nat) (hd : d < 30) (entries : List EnvEntry) (hsays : ∀ en ∈ entries, en.Says env)
    (count : BitVec 64) (hRoot : readHash4 mem rec.arg0 = envStatementRoot H env₀ d entries count)
    (goalExpr : Expr) (hBounded : exprBounded64 goalExpr)
    (hGoal : readHash4 mem (rec.arg0 + 4#64) = exprHash H env₁ goalExpr)
    (hClosed : nPort mem (hdrBundle mem rec.arg0) = 0#64) :
    ∃ traceBlocks : List Block64, (∀ x ∈ traceBlocks, TraceQueriedSponge zkLeanSemBook mem H x rec) ∧
      (HashEvent H (fun x => x ∈ traceBlocks ∨
          x ∈ envStatementBlocks H env₀ d entries count ++ exprHashBlocks H env₁ goalExpr) ∨
        ((∃ pf : Expr, LowTyped ⟨env, []⟩ [] pf goalExpr) ∧
          readHash4 mem rec.ret = zlSettledRoot H (envStatementRoot H env₀ d entries count) (mem (rec.arg0 + 2#64)).1
            (mem (rec.arg0 + 2#64)).2 (BitVec.ofNat 64 d) (exprHash H env₁ goalExpr) (mem (rec.arg0 + 6#64)).1
            (mem (rec.arg0 + 6#64)).2 rec.arg1)) := by
  have hE := (envStatement_built H env₀ hd hsays count).mono fun x hx =>
    List.mem_append_left (exprHashBlocks H env₁ goalExpr) hx
  have hG := hashOf_exprHash H (· ∈ envStatementBlocks H env₀ d entries count ++ exprHashBlocks H env₁ goalExpr) env₁
    goalExpr hBounded fun x hx => List.mem_append_right _ hx
  rw [← hRoot] at hE
  rw [← hGoal] at hG
  have h := zkLeanSemBook_regions_sound H mem rec hsem hentry hok env _ _ count _ hE goalExpr hG hClosed
  rw [hGoal] at h
  exact h

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zkLeanSemBook_regions_sound
  PanZk.ZkLean.SemVmBookSound.zkLeanSemBook_reflect_sound
  PanZk.ZkLean.SemVmBookSound.zkLeanSemBook_reflect_built_sound
  PanZk.ZkLean.SemVmBookSound.envStatement_built
  PanZk.ZkLean.SemVmBookSound.zkLeanSemBook_built_env_sound
