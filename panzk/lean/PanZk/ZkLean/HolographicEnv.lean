-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ZkLeanWholeBook
import Dsig.Emit.TurboShake

/-!
# PanZk.ZkLean.HolographicEnv — the statement a receiver of a `.zolean` proof pins, computed from an environment and a goal

A receiver holds two 48-byte digests, `holographicEnvRoot` of the environment and `holographicGoalHash` of the goal, and compares one
settled root with the public output of the proof. This module computes them from `PanZk.ZkLean.Env` and `Expr`, and proves what they say of
an accepted run of `zkLeanSemBook`:

* `holographicEnvRoot_eq_book_envRoot`: the header carries `holographicEnvRoot` of the entries exactly when the environment table that the run
  opens has their Merkle root, depth and count; and `envTable_opens_iff`: that table opens to the leaf blocks of the entries and no others.
* `holographicGoalHash_eq_exprTable_hash`: the header carries `holographicGoalHash goal` exactly when the hash of its goal row is `exprHash goal`,
  and the expression in that row is then `goal`. The book leaves the constructor bit and bits `11..15` of a row's summary word to the prover, so
  a row of `goal` may carry another hash; a header with such a hash is not the one the receiver pins.
* `receiver_sound`: from the public words alone. The settled root that a receiver computes from entries true of `env` and a goal comes out of an
  accepted run only if the goal is inhabited over `env`, or a hash event is exhibited among the blocks of the run and the statement.

The entries are `entriesOf`: the type of each constant, the value of each definition and the rules of each recursor, at the closed levels `grid`
gives its parameters. `EnvEntry.check` decides that each is true of `env`.

All of this is over any sponge `H`; `ts12` is the one the VM runs, one block of TurboSHAKE256 with domain byte `0x1F`.
-/

namespace PanZk.ZkLean.HolographicEnv

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound

set_option autoImplicit false

/-! ## The sponge -/

/-- 64 bytes in, 32 bytes out: one twelve-round permutation. -/
def ts12 : Sponge64 := fun (a, b, c, d, e, f, g, h) =>
  let st := Dsig.Emit.keccakP12
    { a00 := ⟨a⟩, a01 := ⟨b⟩, a02 := ⟨c⟩, a03 := ⟨d⟩, a04 := ⟨e⟩, a05 := ⟨f⟩, a06 := ⟨g⟩, a07 := ⟨h⟩
      a08 := 0x1F, a16 := 0x8000000000000000 }
  (st.a00.toBitVec, st.a01.toBitVec, st.a02.toBitVec, st.a03.toBitVec)

/-! ## The two digests -/

/-- The 48-byte root of an environment table of depth `d` with `count` entries under the Merkle root `root`. -/
def envRoot48 (H : Sponge64) (d : Nat) (count : BitVec 64) (root : Hash256) : Digest48 :=
  let lo := H (envRootBlock d count root)
  let hi := envRootHi H (BitVec.ofNat 64 d) count root lo
  ⟨lo, hi.1, hi.2⟩

/-- The least depth with room for `n` leaves. -/
def tableDepth (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

theorem le_two_pow_tableDepth (n : Nat) : n ≤ 2 ^ tableDepth n := by
  unfold tableDepth
  split
  · simpa using ‹n ≤ 1›
  · have := @Nat.lt_log2_self (n - 1)
    omega

/-- **The environment root of `entries`.** `env₀` decides the constructor bits of the hashed summary words. -/
def holographicEnvRoot (H : Sponge64) (env₀ : Env) (entries : List EnvEntry) : Digest48 :=
  envRoot48 H (tableDepth entries.length) (BitVec.ofNat 64 entries.length) (envStatementTree H env₀ (tableDepth entries.length) entries).root

/-- **The hash of a goal.** -/
def holographicGoalHash (H : Sponge64) (env₀ : Env) (goal : Expr) : Digest48 :=
  let gh := exprHash H env₀ goal
  ⟨gh, (goalHashHi H gh).1, (goalHashHi H gh).2⟩

/-- The settled root of a closed proof in `mode` (`0` for a theorem): what a receiver compares with the public output. -/
def settledRoot (H : Sponge64) (env : Digest48) (depth : Nat) (goal : Digest48) (mode : BitVec 64) : Hash256 :=
  zlSettledRoot H env.lo env.w4 env.w5 (BitVec.ofNat 64 depth) goal.lo goal.w4 goal.w5 mode

/-! ## The entries of an environment -/

/-- Every assignment of `0` or `1` to `k` parameters. -/
def zeroOne : Nat → List (List Level)
  | 0 => [[]]
  | k + 1 => (zeroOne k).flatMap fun us => [.zero :: us, .succ .zero :: us]

/-- The four arities of a recursor's rule, sixteen bits each: before the major premise, of the constructor, kept, and dropped. -/
def ruleArities (ri : RecInfo) (rule : RecRule) : BitVec 64 :=
  BitVec.ofNat 64 (ri.nparams + ri.nmotives + ri.nminors + ri.nindices) ||| BitVec.ofNat 64 (ri.nparams + rule.nfields) <<< 16 |||
    BitVec.ofNat 64 (ri.nparams + ri.nmotives + ri.nminors) <<< 32 ||| BitVec.ofNat 64 ri.nparams <<< 48

/-- What is published of the constant `ci` at the levels `us`. The hashes are placeholders: `EnvEntry.canon` computes them. -/
def entriesAt (kind : ConstInfo → BitVec 64) (ci : ConstInfo) (us : List Level) : List EnvEntry :=
  .typing ci.name (kind ci) ci (.inst us zeroHash256) ::
    match ci.kind with
    | .defn v => [.delta ci.name 1#64 ci.lparams v (.inst us zeroHash256)]
    | .recursor ri => ri.rules.map fun rule => .schema ci.name rule.ctor (ruleArities ri rule) ci.lparams ri rule (.inst us zeroHash256)
    | _ => []

/-- The entries of the constants `order` of `env`, each at the levels of `grid`. -/
def entriesOf (kind : ConstInfo → BitVec 64) (grid : Nat → List (List Level)) (env : Env) (order : List Nat) : List EnvEntry :=
  order.flatMap fun c => match env.find? c with
    | some ci => (grid ci.lparams.length).flatMap (entriesAt kind ci)
    | none => []

/-- The receiver's check of its entries. -/
def entriesOk (env : Env) (entries : List EnvEntry) : Bool :=
  entries.all (EnvEntry.check env) && decide (tableDepth entries.length < 30)

theorem entriesOk_says {env : Env} {entries : List EnvEntry} (h : entriesOk env entries = true) :
    (∀ en ∈ entries, en.Says env) ∧ tableDepth entries.length < 30 := by
  simp only [entriesOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨fun en he => EnvEntry.says_of_check (List.all_eq_true.mp h.1 en he), h.2⟩

/-! ## The environment table opens to its entries and nothing else -/

/-- The siblings on the way from leaf `i` to the root. -/
def path {H : Sponge64} : {d : Nat} → MerkleTree H d → Nat → List Hash256
  | 0, _, _ => []
  | d + 1, .branch l r, i => if i < 2 ^ d then path l i ++ [r.root] else path r (i - 2 ^ d) ++ [l.root]

theorem path_climbs {H : Sponge64} : ∀ {d : Nat} (t : MerkleTree H d) (i : Nat), i < 2 ^ d →
    (path t i).length = d ∧ merkleClimb H (t.getLeaf i) i (path t i) = t.root ∧
      ∀ b ∈ merkleClimbBlocks H (t.getLeaf i) i (path t i), b ∈ merkleTreeBlocks t
  | 0, .leaf _, _, _ => ⟨rfl, rfl, fun _ hb => by simp [path, merkleClimbBlocks] at hb⟩
  | d + 1, .branch l r, i, hi => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases h : i < 2 ^ d
    · obtain ⟨h1, h2, h3⟩ := path_climbs l i h
      have hdiv : i / 2 ^ d = 0 := Nat.div_eq_of_lt h
      simp only [path, h, ↓reduceIte, MerkleTree.getLeaf]
      refine ⟨by simp [h1], ?_, fun b hb => ?_⟩
      · rw [merkleClimb_append, h1, hdiv, h2]; rfl
      · rw [merkleClimbBlocks_append, h1, hdiv, h2] at hb
        rcases List.mem_append.mp hb with hb | hb
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (h3 b hb))
        · simp only [merkleClimbBlocks, Nat.zero_mod, ↓reduceIte, List.mem_singleton] at hb
          subst hb; exact List.mem_cons_self
    · obtain ⟨h1, h2, h3⟩ := path_climbs r (i - 2 ^ d) (by omega)
      have hpos := Nat.two_pow_pos d
      have hdiv : i / 2 ^ d = 1 := by rw [Nat.div_eq_sub_div hpos (by omega), Nat.div_eq_of_lt (by omega)]
      have m := merkleClimb_mask_high H (path r (i - 2 ^ d)) (r.getLeaf (i - 2 ^ d)) i (by rw [h1]; omega) (by rw [h1]; omega)
      have mb := merkleClimbBlocks_mask_high H (path r (i - 2 ^ d)) (r.getLeaf (i - 2 ^ d)) i (by rw [h1]; omega) (by rw [h1]; omega)
      rw [h1] at m mb
      simp only [path, h, ↓reduceIte, MerkleTree.getLeaf]
      refine ⟨by simp [h1], ?_, fun b hb => ?_⟩
      · rw [merkleClimb_append, h1, hdiv, ← m, h2]; rfl
      · rw [merkleClimbBlocks_append, h1, hdiv, ← m, h2, ← mb] at hb
        rcases List.mem_append.mp hb with hb | hb
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (h3 b hb))
        · simp only [merkleClimbBlocks, show ¬ (1 % 2 = 0) by decide, ↓reduceIte, List.mem_singleton] at hb
          subst hb; exact List.mem_cons_self

/-- `x` is a leaf that a Merkle opening (`R_2`) under `root` at depth `d` accepts, with every block hashed on the way in `Q`. -/
def Opens (H : Sponge64) (Q : Block64 → Prop) (d : Nat) (root : Hash256) (x : Block64) : Prop :=
  ∃ (i : Nat) (p : List Hash256), p.length = d ∧ i < 2 ^ d ∧ (∀ b ∈ merkleClimbBlocks H (H x) i p, Q b) ∧ merkleClimb H (H x) i p = root

/-- **The table under the root of `entries` opens to their leaf blocks and to no others**, where no two blocks of `Q` collide and none hashes
to zero. -/
theorem envTable_opens_iff {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) (hZ : ¬ ZeroPreimageAmong H Q) (env₀ : Env)
    {entries : List EnvEntry} {d : Nat} (hd : entries.length ≤ 2 ^ d) (count : BitVec 64)
    (hQ : ∀ b ∈ envStatementBlocks H env₀ d entries count, Q b) {x : Block64} (hx : Q x) :
    Opens H Q d (envStatementTree H env₀ d entries).root x ↔ ∃ en ∈ entries, (en.canon H env₀).block H = some x := by
  have hT : ∀ b ∈ merkleTreeBlocks (envStatementTree H env₀ d entries), Q b := fun b hb =>
    hQ b (List.mem_cons_of_mem _ (List.mem_append_left _ hb))
  have hleaf : ∀ i < 2 ^ d, (envStatementTree H env₀ d entries).getLeaf i =
      ((entries[i]?).map fun en => (en.canon H env₀).hash H).getD zeroHash256 := fun i hi => by
    rw [envStatementTree, buildEnvTree_commits H d _ i hi, List.getElem?_map, Option.map_map]; rfl
  constructor
  · rintro ⟨i, p, hl, hi, hb, hr⟩
    have h := merkleClimb_sound_on hH _ (H x) i p hT hb hl hi hr
    rw [hleaf i hi] at h
    cases he : entries[i]? with
    | none => rw [he] at h; exact absurd ⟨x, hx, h⟩ hZ
    | some en =>
      rw [he] at h
      have hm : en ∈ entries := List.mem_of_getElem? he
      simp only [Option.map_some, Option.getD_some, EnvEntry.hash] at h
      cases hk : (en.canon H env₀).block H with
      | none => rw [hk] at h; exact absurd ⟨x, hx, h⟩ hZ
      | some y =>
        rw [hk] at h
        have hy : Q y := hQ y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨en, hm, List.mem_append_left _ (by rw [hk]; exact List.mem_singleton_self y)⟩)))
        exact ⟨en, hm, by rw [hk, hH _ _ hx hy h]⟩
  · rintro ⟨en, hm, hk⟩
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    have hi' : i < 2 ^ d := Nat.lt_of_lt_of_le hi hd
    obtain ⟨h1, h2, h3⟩ := path_climbs (envStatementTree H env₀ d entries) i hi'
    have hx' : (envStatementTree H env₀ d entries).getLeaf i = H x := by
      rw [hleaf i hi', List.getElem?_eq_getElem hi, he]
      simp only [Option.map_some, Option.getD_some, EnvEntry.hash, hk]
    rw [hx'] at h2 h3
    exact ⟨i, _, h1, hi', fun b hb => hT b (h3 b hb), h2⟩

/-! ## What the root region checked of the two digests -/

/-- The 48-byte environment root and goal hash in the header at `hdr`. -/
def headerEnv (mem : Heap) (hdr : BitVec 64) : Digest48 := ⟨readHash4 mem hdr, (mem (hdr + 2#64)).1, (mem (hdr + 2#64)).2⟩
def headerGoal (mem : Heap) (hdr : BitVec 64) : Digest48 := ⟨readHash4 mem (hdr + 4#64), (mem (hdr + 6#64)).1, (mem (hdr + 6#64)).2⟩

/-- The depth, count and Merkle root of the environment table that a run with the header `hdr` opens. -/
abbrev tableDepthOf (mem : Heap) (hdr : BitVec 64) : BitVec 64 := (mem (hdrBundle mem hdr + 10#64)).1 &&& 0xFF#64
abbrev tableCountOf (mem : Heap) (hdr : BitVec 64) : BitVec 64 := (mem (hdr + 2#64 ^^^ 1#64)).1
abbrev tableRootOf (mem : Heap) (hdr : BitVec 64) : Hash256 := readHash4 mem (hdrBundle mem hdr)

section Root
variable {H : Sponge64} {Q : Block64 → Prop} {CallOk : SRec → Prop} {mem : Heap} {hdr mode ret : BitVec 64}

theorem headerEnv_iff (hR : RootSpec H Q CallOk mem hdr mode ret) (hH : SpongeInjOn H Q) {d : Nat} {count : BitVec 64} {root : Hash256}
    (hq : Q (envRootBlock d count root)) :
    headerEnv mem hdr = envRoot48 H d count root ↔
      tableDepthOf mem hdr = BitVec.ofNat 64 d ∧ tableCountOf mem hdr = count ∧ tableRootOf mem hdr = root := by
  constructor
  · intro h
    have hlo : readHash4 mem hdr = H (envRootBlock d count root) := congrArg Digest48.lo h
    obtain ⟨_, h1, h2, r0, r1, r2, r3, _⟩ := block64_eq (hH _ _ hR.envQ hq (hR.envH.symm.trans hlo))
    exact ⟨h1, h2, hash256_of_words r0 r1 r2 r3⟩
  · rintro ⟨h1, h2, h3⟩
    have hlo : readHash4 mem hdr = H (envRootBlock d count root) := by rw [envRootBlock, ← h1, ← h2, ← h3]; exact hR.envH
    have hhi := hR.envHi
    rw [hlo] at hhi
    simp only [tableDepthOf, tableCountOf, tableRootOf] at h1 h2 h3
    rw [h1, h2, h3] at hhi
    simp only [headerEnv, envRoot48, hlo, hhi]

theorem headerGoal_iff (hR : RootSpec H Q CallOk mem hdr mode ret) (env₀ : Env) (goal : Expr) :
    headerGoal mem hdr = holographicGoalHash H env₀ goal ↔ readHash4 mem (hdr + 4#64) = exprHash H env₀ goal := by
  constructor
  · exact congrArg Digest48.lo
  · intro h
    simp only [headerGoal, holographicGoalHash, hR.goalHi, h]

end Root

/-- An expression of the table has the hash of `goal` exactly when it is `goal`. -/
theorem hashOf_goal_iff {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) {env₀ : Env} {goal : Expr} (hb : exprBounded64 goal)
    (hq : ∀ x ∈ exprHashBlocks H env₀ goal, Q x) (e : Expr) : HashOf H Q e (exprHash H env₀ goal) ↔ e = goal :=
  ⟨fun h => h.eq_of_exprHash hH hb hq, fun h => h ▸ hashOf_exprHash H Q env₀ goal hb hq⟩

/-! ## An accepted run -/

/-- Read the root facts with a specified list covering the run's hash queries. -/
theorem root_of_scoped {H : Sponge64} {mem : Heap} {rec : SRec} {blocks : List Block64}
    (hscoped : BookSem zkLeanSemBook mem (ScopedSemSponge H (· ∈ blocks)) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) (stmt : List Block64) :
    let Q := fun x => x ∈ blocks ∨ x ∈ stmt
    RootSpec H Q (Ran H Q mem) mem rec.arg0 rec.arg1 rec.ret := by
  intro Q
  have hran : Ran H Q mem rec := bookSem_mono_sponge (fun w hw => by
    rcases w with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | ⟨i4, _ | ⟨i5, _ | ⟨i6, _ | ⟨i7, _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try exact hw.elim
    cases rest with
    | cons _ _ => exact hw.elim
    | nil => exact ⟨Or.inl hw.1, hw.2⟩) hscoped
  have hcall := ran_called hran hok
  rw [hentry] at hcall
  exact ran_region (k := 0) rfl (by decide) (Spec := fun a0 a1 ret => RootSpec H Q (Ran H Q mem) mem a0 a1 ret)
    (zlRootSrc_eval_sound H Q mem _) hcall

/-- The root region's facts about an accepted run, over the blocks the run hashed and any others. -/
theorem root_of_accepted {H : Sponge64} {mem : Heap} {rec : SRec} (hsem : BookSem zkLeanSemBook mem (SemSponge H) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) :
    ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge zkLeanSemBook mem H x rec) ∧
      ∀ stmt : List Block64, let Q := fun x => x ∈ blocks ∨ x ∈ stmt
        RootSpec H Q (Ran H Q mem) mem rec.arg0 rec.arg1 rec.ret := by
  obtain ⟨blocks, hqd, hscoped⟩ := bookSem_extract_spongeQueries hsem
  exact ⟨blocks, hqd, root_of_scoped hscoped hentry hok⟩

/-- **The header of an accepted run carries the root of `entries` exactly when the table it opens is theirs**, or two blocks collide. -/
theorem holographicEnvRoot_eq_book_envRoot {H : Sponge64} {mem : Heap} {rec : SRec} (hsem : BookSem zkLeanSemBook mem (SemSponge H) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) (env₀ : Env) (entries : List EnvEntry) :
    let d := tableDepth entries.length
    let count := BitVec.ofNat 64 entries.length
    ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge zkLeanSemBook mem H x rec) ∧
      (CollisionAmong H (fun x => x ∈ blocks ∨ x ∈ envStatementBlocks H env₀ d entries count) ∨
        (headerEnv mem rec.arg0 = holographicEnvRoot H env₀ entries ↔
          tableDepthOf mem rec.arg0 = BitVec.ofNat 64 d ∧ tableCountOf mem rec.arg0 = count ∧
            tableRootOf mem rec.arg0 = (envStatementTree H env₀ d entries).root)) := by
  intro d count
  obtain ⟨blocks, hq, hR⟩ := root_of_accepted hsem hentry hok
  exact ⟨blocks, hq, (collisionAmong_or_injOn H _).imp_right fun hH =>
    headerEnv_iff (hR (envStatementBlocks H env₀ d entries count)) hH (Or.inr List.mem_cons_self)⟩

/-- **The header of an accepted run carries the hash of `goal` exactly when its goal row does, and that row then holds `goal`**, or two
blocks collide. -/
theorem holographicGoalHash_eq_exprTable_hash {H : Sponge64} {mem : Heap} {rec : SRec} (hsem : BookSem zkLeanSemBook mem (SemSponge H) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) (env₀ : Env) (goal : Expr) (hb : exprBounded64 goal) :
    ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge zkLeanSemBook mem H x rec) ∧
      let Q := fun x => x ∈ blocks ∨ x ∈ exprHashBlocks H env₀ goal
      (CollisionAmong H Q ∨
        ((headerGoal mem rec.arg0 = holographicGoalHash H env₀ goal ↔ readHash4 mem (rec.arg0 + 4#64) = exprHash H env₀ goal) ∧
          (headerGoal mem rec.arg0 = holographicGoalHash H env₀ goal →
            ∀ e, HashOf H Q e (readHash4 mem (rec.arg0 + 4#64)) ↔ e = goal))) := by
  obtain ⟨blocks, hq, hR⟩ := root_of_accepted hsem hentry hok
  refine ⟨blocks, hq, ?_⟩
  intro Q
  have hR := hR (exprHashBlocks H env₀ goal)
  refine (collisionAmong_or_injOn H Q).imp_right fun hH => ⟨headerGoal_iff hR env₀ goal, fun h e => ?_⟩
  rw [(headerGoal_iff hR env₀ goal).mp h]
  exact hashOf_goal_iff hH hb (fun x hx => Or.inr hx) e

/-! ## From the settled root alone -/

/-- Where no two blocks collide, a settled root determines the statement in it. -/
theorem settled_inj {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) {er er' gh gh' : Hash256} {acc acc' : BusAcc}
    {er4 er5 d gh4 gh5 mode er4' er5' d' gh4' gh5' mode' : BitVec 64}
    (h : ∀ x ∈ zlSettledBlocks H er er4 er5 d acc gh gh4 gh5 mode, Q x)
    (h' : ∀ x ∈ zlSettledBlocks H er' er4' er5' d' acc' gh' gh4' gh5' mode', Q x)
    (e : zlSettledAcc H er er4 er5 d acc gh gh4 gh5 mode = zlSettledAcc H er' er4' er5' d' acc' gh' gh4' gh5' mode') :
    (er = er' ∧ er4 = er4' ∧ er5 = er5' ∧ d = d') ∧ acc = acc' ∧ gh = gh' ∧ gh4 = gh4' ∧ gh5 = gh5' ∧ mode = mode' := by
  simp only [zlSettledBlocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h h'
  obtain ⟨p, bp, bph, bg, top⟩ := h
  obtain ⟨p', bp', bph', bg', top'⟩ := h'
  unfold zlSettledAcc at e
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := block64_eq (hH _ _ top top' e)
  obtain ⟨_, g0, g1, g2, g3, g4, g5, g6⟩ := block64_eq (hH _ _ bg bg' (hash256_of_words a4 a5 a6 a7))
  obtain ⟨b0, b1, b2, b3, b4, b5, _⟩ := block64_eq (hH _ _ bph bph' (hash256_of_words a0 a1 a2 a3))
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := block64_eq (hH _ _ bp bp' (hash256_of_words b0 b1 b2 b3))
  obtain ⟨_, f0, f1, f2, f3, f4, f5, f6⟩ := block64_eq (hH _ _ p p' (hash256_of_words c0 c1 c2 c3))
  exact ⟨⟨hash256_of_words f0 f1 f2 f3, f4, f5, f6⟩, Prod.ext (hash256_of_words c4 c5 c6 c7) (Prod.ext b4 b5), hash256_of_words g0 g1 g2 g3, g4, g5, g6⟩

/-- Every block a receiver hashes in forming its settled root. -/
def statementBlocks (H : Sponge64) (env₀ env₁ : Env) (entries : List EnvEntry) (goal : Expr) (mode : BitVec 64) : List Block64 :=
  let er := holographicEnvRoot H env₀ entries
  let gh := holographicGoalHash H env₁ goal
  envStatementBlocks H env₀ (tableDepth entries.length) entries (BitVec.ofNat 64 entries.length) ++ exprHashBlocks H env₁ goal ++
    zlSettledBlocks H er.lo er.w4 er.w5 (BitVec.ofNat 64 (tableDepth entries.length)) zeroAcc gh.lo gh.w4 gh.w5 mode

/-- `receiver_sound` for a run whose hash queries are among `blocks`. -/
theorem receiver_scoped {H : Sponge64} {mem : Heap} {rec : SRec}
    {blocks : List Block64} (hsem : BookSem zkLeanSemBook mem (ScopedSemSponge H (· ∈ blocks)) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) (env env₀ env₁ : Env) (entries : List EnvEntry) (hE : entriesOk env entries = true)
    (goal : Expr) (hb : exprBounded64 goal)
    (hS : readHash4 mem rec.ret =
      settledRoot H (holographicEnvRoot H env₀ entries) (tableDepth entries.length) (holographicGoalHash H env₁ goal) rec.arg1) :
    HashEvent H (fun x => x ∈ blocks ∨ x ∈ statementBlocks H env₀ env₁ entries goal rec.arg1) ∨
      ∃ pf : Expr, LowTyped ⟨env, []⟩ [] pf goal := by
  have hR := root_of_scoped hsem hentry hok (statementBlocks H env₀ env₁ entries goal rec.arg1)
  obtain ⟨hsays, hd⟩ := entriesOk_says hE
  rcases collisionAmong_or_injOn H _ with hC | hH
  · exact Or.inl (Or.inl hC)
  by_cases hZ : ZeroPreimageAmong H fun x => x ∈ blocks ∨ x ∈ statementBlocks H env₀ env₁ entries goal rec.arg1
  · exact Or.inl (Or.inr hZ)
  refine Or.inr ?_
  obtain ⟨acc, _, hport, hsettled, hsQ⟩ := hR.settledAcc
  have pins := settled_inj hH hsQ (fun x hx => Or.inr (List.mem_append_right _ hx))
    (hsettled.symm.trans (hS.trans (zlSettledAcc_zero ..).symm))
  have hClosed : nPort mem (hdrBundle mem rec.arg0) = 0#64 := Classical.byContradiction fun hn => by
    obtain ⟨st, r, hc, ha, _⟩ := hport hn
    have hlt : (nPort mem (hdrBundle mem rec.arg0)).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := (mem (hdrBundle mem rec.arg0 + 10#64)).2.isLt
      omega
    obtain ⟨u1, u2⟩ := pack32_unpack 0#64 (nPort mem (hdrBundle mem rec.arg0))
    have e1 : lo32 (packW 0#64 (nPort mem (hdrBundle mem rec.arg0))) = 0#64 := u1
    have e2 : hi32 (packW 0#64 (nPort mem (hdrBundle mem rec.arg0))) = nPort mem (hdrBundle mem rec.arg0) := u2.trans (lo32_of_lt hlt)
    have hpos : 0 < (nPort mem (hdrBundle mem rec.arg0)).toNat := Nat.pos_of_ne_zero fun h0 => hn (BitVec.eq_of_toNat_eq h0)
    obtain ⟨_, lo', hi', hret, _, hlast⟩ := ran_bus _ rfl hc
    rw [e1, e2] at hlast
    obtain ⟨x, hx, hxe⟩ := hlast hpos
    refine hZ ⟨x, hx, hxe.symm.trans ?_⟩
    rw [show lo' = (mem r).2 from (congrArg (fun h : Hash256 => h.2.1) hret).symm,
      show hi' = (mem (r ^^^ 1#64)).1 from (congrArg (fun h : Hash256 => h.2.2.1) hret).symm, ← ha, pins.2.1]
    rfl
  have hEnv := (envStatement_built H env₀ hd hsays (BitVec.ofNat 64 entries.length)).mono
    (P' := fun x => x ∈ blocks ∨ x ∈ statementBlocks H env₀ env₁ entries goal rec.arg1)
    fun x hx => Or.inr (List.mem_append_left _ (List.mem_append_left _ hx))
  rw [show envStatementRoot H env₀ (tableDepth entries.length) entries (BitVec.ofNat 64 entries.length) = readHash4 mem rec.arg0 from
    pins.1.1.symm] at hEnv
  obtain ⟨F, hNat, _⟩ := runFacts_of_root hEnv hR hH hZ
  obtain ⟨pf, g, hh, ht⟩ := goal_of_root F hNat hR hClosed
  rw [show readHash4 mem (rec.arg0 + 4#64) = exprHash H env₁ goal from pins.2.2.1] at hh
  exact ⟨pf, (hashOf_goal_iff hH hb (fun x hx => Or.inr (List.mem_append_left _ (List.mem_append_right _ hx))) g).mp hh ▸ ht⟩

/-- **What a receiver learns from a settled root it computed itself.** Its entries pass its check against `env`; the public output of an
accepted run is the settled root of their environment root and the hash of `goal`, with the bus accumulator of no ports. Then `goal` has a
closed term over `env`, or the blocks of the run and of the receiver's own computation exhibit a hash event. Nothing is assumed of the run's
memory: the settled root fixes the header, and a run with a port has an accumulator that is a hash, which is zero only by an event. -/
theorem receiver_sound {H : Sponge64} {mem : Heap} {rec : SRec} (hsem : BookSem zkLeanSemBook mem (SemSponge H) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) (env env₀ env₁ : Env) (entries : List EnvEntry) (hE : entriesOk env entries = true)
    (goal : Expr) (hb : exprBounded64 goal)
    (hS : readHash4 mem rec.ret =
      settledRoot H (holographicEnvRoot H env₀ entries) (tableDepth entries.length) (holographicGoalHash H env₁ goal) rec.arg1) :
    ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge zkLeanSemBook mem H x rec) ∧
      (HashEvent H (fun x => x ∈ blocks ∨ x ∈ statementBlocks H env₀ env₁ entries goal rec.arg1) ∨
        ∃ pf : Expr, LowTyped ⟨env, []⟩ [] pf goal) := by
  obtain ⟨blocks, hq, hscoped⟩ := bookSem_extract_spongeQueries hsem
  exact ⟨blocks, hq, receiver_scoped hscoped hentry hok env env₀ env₁ entries hE goal hb hS⟩

set_option synthInstance.maxSize 512 in
/-- A receiver with the query log can check a single digest-indexed record for
both the run and its statement. Zero is reserved for empty slots. -/
def blockLogChecks (H : Sponge64) (record : Hash256 → Option Block64) (blocks : List Block64) : Bool :=
  blocks.all fun x =>
    let h := H x
    decide (record h = some x) &&
      decide (h ≠ zeroHash256)

theorem blockLogChecks_sound {H : Sponge64} {record : Hash256 → Option Block64} {run stmt : List Block64}
    (h : blockLogChecks H record (run ++ stmt) = true) :
    ¬ HashEvent H (fun x => x ∈ run ∨ x ∈ stmt) := by
  simp only [blockLogChecks, List.all_eq_true, List.mem_append, Bool.and_eq_true, decide_eq_true_eq] at h
  rintro (⟨x, y, hx, hy, ne, eq⟩ | ⟨x, hx, zero⟩)
  · exact ne (Option.some.inj ((h x hx).1.symm.trans ((congrArg record eq).trans (h y hy).1)))
  · exact (h x hx).2 zero

/-- With the run scoped to the supplied blocks and the combined record checked,
the settled root gives an inhabitant with no remaining hash alternative. -/
theorem receiver_of_checked_log {H : Sponge64} {mem : Heap} {rec : SRec}
    {blocks : List Block64} (hsem : BookSem zkLeanSemBook mem (ScopedSemSponge H (· ∈ blocks)) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) (env env₀ env₁ : Env) (entries : List EnvEntry) (hE : entriesOk env entries = true)
    (goal : Expr) (hb : exprBounded64 goal)
    (hS : readHash4 mem rec.ret =
      settledRoot H (holographicEnvRoot H env₀ entries) (tableDepth entries.length) (holographicGoalHash H env₁ goal) rec.arg1)
    {record : Hash256 → Option Block64}
    (ok : blockLogChecks H record (blocks ++ statementBlocks H env₀ env₁ entries goal rec.arg1) = true) :
    ∃ pf : Expr, LowTyped ⟨env, []⟩ [] pf goal :=
  (receiver_scoped hsem hentry hok env env₀ env₁ entries hE goal hb hS).resolve_left
    (blockLogChecks_sound ok)

/-- A repeated block in a two-entry environment log may be read again. An
incomplete record or a reserved output fails even with the right input recorded. -/
theorem blockLogChecks_examples :
    let x := envRootBlock 1 2#64 zeroHash256
    let y := envRootBlock 2 3#64 zeroHash256
    let H : Sponge64 := fun b => (1#64, b.2.1, 0#64, 0#64)
    let record := fun h : Hash256 => if h.2.1 = 1#64 then some x else some y
    blockLogChecks H record [x, y, x] = true ∧
      blockLogChecks H (fun _ => some x) [x, y] = false ∧
      blockLogChecks (fun _ => zeroHash256) (fun _ => some x) [x] = false ∧
      blockLogChecks (fun _ => (domExprNode, 1#64, 0#64, 0#64)) (fun _ => some x) [x] = true := by decide

/-- `entriesOk` accepts `.nat` entries for environments with canonical `Nat.add`/`Nat.mul` as well
as `Nat`-only environments using undeclared sentinel IDs, and refuses swapped or bogus operators. -/
theorem entriesOk_nat_examples :
    entriesOk NatOpSound.Examples.standardNatRecEnv [.nat 1 2 3 5 6] = true ∧
      entriesOk NatOpSound.Examples.natOnlyEnv [.nat 1 2 3 0xFFFF_FFF1 0xFFFF_FFF2] = true ∧
      entriesOk NatOpSound.Examples.standardNatRecEnv [.nat 1 2 3 6 5] = false ∧
      entriesOk NatOpSound.Examples.standardNatRecEnv [.nat 1 2 3 7 6] = false := by
  decide +kernel

end PanZk.ZkLean.HolographicEnv

#assert_std_axioms
  PanZk.ZkLean.HolographicEnv.path_climbs
  PanZk.ZkLean.HolographicEnv.envTable_opens_iff
  PanZk.ZkLean.HolographicEnv.holographicEnvRoot_eq_book_envRoot
  PanZk.ZkLean.HolographicEnv.holographicGoalHash_eq_exprTable_hash
  PanZk.ZkLean.HolographicEnv.settled_inj
  PanZk.ZkLean.HolographicEnv.receiver_sound
  PanZk.ZkLean.HolographicEnv.blockLogChecks_sound
  PanZk.ZkLean.HolographicEnv.receiver_of_checked_log
  PanZk.ZkLean.HolographicEnv.blockLogChecks_examples
  PanZk.ZkLean.HolographicEnv.entriesOk_nat_examples
