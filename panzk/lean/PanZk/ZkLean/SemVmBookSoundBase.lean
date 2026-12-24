import PanZk.ZkLean.SemVmBookTraps

/-!
# `PanZk.ZkLean.SemVmBookSoundBase`: Trace-Scoped Sponge Extraction & Finite-Query Injectivity

Foundational infrastructure shared by the `zkLeanSemBook` and `zkHolSemBook` whole-book soundness
proofs:

1. **Trace-Scoped Sponge Relation (`ScopedSemSponge` & `bookSem_extract_spongeQueries`):**
   Every `BookSem book mem (SemSponge H) rec` execution makes only finitely many `.hash` queries.
   `bookSem_extract_spongeQueries` extracts an explicit finite list `traceBlocks : List Block64`
   consisting exclusively of blocks queried by `.hash` operations in the execution, upgrading
   `BookSem book mem (SemSponge H) rec` to `BookSem book mem (ScopedSemSponge H (· ∈ traceBlocks)) rec`.
   As a result, every collision or zero-preimage escape clause is scoped to the finite union of the
   execution's sponge queries and the public statement's sponge queries (`CollisionAmong H Q`),
   eliminating global counting-vacuous `∃ b₁ ≠ b₂, H b₁ = H b₂` predicates.
2. **Trace-Scoped Merkle & AST Hash Injectivity (`merkleClimb_sound_on`, `exprHash_inj_on`):**
   Proves `merkleClimb`, `lvlHash`, `lvlListHash`, and `exprHash` injectivity assuming only
   `SpongeInjOn H Q` on a set `Q` containing the specific blocks hashed by the two values compared.
3. **Adversarial `[C-07]` Odd-Pointer Allocation Tooth (`tooth_c07_odd_hashAlloc_addK_forges_merkle_root`).**
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.ExecLookup
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false

/-- Bit `0` of a SemVM mask word, in the `getElem` form the guard hypotheses of `sop_bvcgen` carry. -/
theorem maskOf_getElem_zero (b : Bool) : (maskOf b)[0] = b := by cases b <;> rfl

/-! ## 1. Trace-Scoped Sponge Relation & Finite Query Extraction from `BookSem` -/

/-- Canonical 12-word `SemVm` sponge relation restricted to blocks satisfying `QRun`. -/
def ScopedSemSponge (H : Sponge64) (QRun : Block64 → Prop) : SpongeRel
  | [i0, i1, i2, i3, i4, i5, i6, i7, o0, o1, o2, o3] =>
      QRun (i0, i1, i2, i3, i4, i5, i6, i7) ∧
      (o0, o1, o2, o3) = H (i0, i1, i2, i3, i4, i5, i6, i7)
  | _ => False

/-- Non-vacuous trace-scoped preimage of `zeroHash256` under `domHolLeaf` inside query set `Q`. -/
def HolEmptyLeafPreimageAmong (H : Sponge64) (Q : Block64 → Prop) : Prop :=
  ∃ b : Block64, Q b ∧ b.1 = domHolLeaf ∧ H b = zeroHash256

/-- Extract the 8-word input block of a well-formed 12-word `.hash` log entry. -/
def querySpongeBlock? : Query × Reply → Option Block64
  | (.hash ins _, rep) =>
      match ins ++ rep with
      | [i0, i1, i2, i3, i4, i5, i6, i7, _, _, _, _] =>
          some (i0, i1, i2, i3, i4, i5, i6, i7)
      | _ => none
  | _ => none

/-- Predicate witnessing that `b : Block64` was hashed with output `H b` in `log`. -/
def BlockLoggedIn (H : Sponge64) (b : Block64) (log : List (Query × Reply)) : Prop :=
  ∃ ins nout rep, (.hash ins nout, rep) ∈ log ∧
    ins ++ rep = [b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1,
      b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, (H b).1, (H b).2.1, (H b).2.2.1, (H b).2.2.2]

/-- Inductive witness that `b : Block64` was genuinely queried on a `.hash` port of some region
activation inside a `BookSem` execution tree. -/
inductive TraceQueriedSponge (book : SemBook) (mem : Heap) (H : Sponge64) (b : Block64) :
    SRec → Prop where
  | here {r : SRec} {src : SemSrc} {rs : List Reply}
      (hsrc : src ∈ book.srcs)
      (hreg : BitVec.ofNat 64 src.regionId = r.region)
      (hcl : r.carry.length = src.ncarry)
      (hret : (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).ret = r.ret)
      (hfo : (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).fuelOut = r.fuelOut)
      (hst : (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).status = r.status)
      (hlog : ∀ q ∈ (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log, ReplyOk mem (SemSponge H) q)
      (hblk : BlockLoggedIn H b (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log) :
      TraceQueriedSponge book mem H b r
  | step {r c : SRec} {calls : List SRec}
      (hruns : Runs book mem (SemSponge H) r calls)
      (hmem : c ∈ calls)
      (hsub : TraceQueriedSponge book mem H b c) :
      TraceQueriedSponge book mem H b r

theorem replyOk_mono_sponge {mem : Heap} {sp₁ sp₂ : SpongeRel}
    (hmono : ∀ w, sp₁ w → sp₂ w) {qr : Query × Reply}
    (h : ReplyOk mem sp₁ qr) : ReplyOk mem sp₂ qr := by
  rcases qr with ⟨q, r⟩
  cases q <;> simp only [ReplyOk] at h ⊢
  · exact h
  · exact h
  · exact ⟨h.1, hmono _ h.2⟩
  · exact h
  · exact h

theorem runs_mono_sponge {book : SemBook} {mem : Heap} {sp₁ sp₂ : SpongeRel}
    (hmono : ∀ w, sp₁ w → sp₂ w) {r : SRec} {calls : List SRec}
    (h : Runs book mem sp₁ r calls) : Runs book mem sp₂ r calls := by
  obtain ⟨src, hsrc, hreg, hcl, rs, hret, hfo, hst, hcalls, hrep⟩ := h
  exact ⟨src, hsrc, hreg, hcl, rs, hret, hfo, hst, hcalls,
    fun q hq => replyOk_mono_sponge hmono (hrep q hq)⟩

theorem bookSem_mono_sponge {book : SemBook} {mem : Heap} {sp₁ sp₂ : SpongeRel}
    (hmono : ∀ w, sp₁ w → sp₂ w) {r : SRec}
    (h : BookSem book mem sp₁ r) : BookSem book mem sp₂ r := by
  induction h with
  | mk r0 calls hruns _ ih =>
    exact Derives.mk r0 calls (runs_mono_sponge hmono hruns) ih

private theorem fin_collect_lists {α β : Type} (P : α → List β → Prop) :
    ∀ (xs : List α), (∀ x ∈ xs, ∃ L : List β, P x L) →
      ∃ big : List β,
        (∀ b ∈ big, ∃ x ∈ xs, ∃ L, P x L ∧ b ∈ L) ∧
        (∀ x ∈ xs, ∃ L, (∀ b ∈ L, b ∈ big) ∧ P x L)
  | [], _ => ⟨[], by simp⟩
  | x :: xs, hall => by
    obtain ⟨Lx, hPx⟩ := hall x List.mem_cons_self
    obtain ⟨bigTl, hTlOrig, hTlCov⟩ :=
      fin_collect_lists P xs (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    refine ⟨Lx ++ bigTl, ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hbx | hbt
      · exact ⟨x, List.mem_cons_self, Lx, hPx, hbx⟩
      · obtain ⟨y, hy, Ly, hPy, hby⟩ := hTlOrig b hbt
        exact ⟨y, List.mem_cons_of_mem _ hy, Ly, hPy, hby⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact ⟨Lx, fun b hb => List.mem_append_left bigTl hb, hPx⟩
      · obtain ⟨Ly, hSub, hPy⟩ := hTlCov y hyt
        exact ⟨Ly, fun b hb => List.mem_append_right Lx (hSub b hb), hPy⟩

/-- **Finite Sponge Query Extraction (`bookSem_extract_spongeQueries`):**
Every `BookSem book mem (SemSponge H) rec` derivation queries only a finite list
`traceBlocks : List Block64` of 8-word sponge blocks, every `b ∈ traceBlocks` is a genuine
`TraceQueriedSponge book mem H b rec` query of the execution, and `rec` satisfies
`BookSem book mem (ScopedSemSponge H (· ∈ traceBlocks)) rec`. -/
theorem bookSem_extract_spongeQueries {book : SemBook} {mem : Heap} {H : Sponge64} {rec : SRec}
    (hsem : BookSem book mem (SemSponge H) rec) :
    ∃ traceBlocks : List Block64,
      (∀ b ∈ traceBlocks, TraceQueriedSponge book mem H b rec) ∧
      BookSem book mem (ScopedSemSponge H (· ∈ traceBlocks)) rec := by
  induction hsem with
  | mk r0 calls hruns hsub ih =>
    obtain ⟨bigSub, hSubOrig, hSubCov⟩ := fin_collect_lists
      (fun c L => (∀ b ∈ L, TraceQueriedSponge book mem H b c) ∧
                  BookSem book mem (ScopedSemSponge H (· ∈ L)) c)
      calls ih
    have hrunsCopy := hruns
    obtain ⟨src, hsrc, hreg, hcl, rs, hret, hfo, hst, hcalls, hrep⟩ := hruns
    let log := (evalSrc src r0.arg0 r0.arg1 r0.fuelIn r0.carry rs).log
    let localBlocks : List Block64 := log.filterMap querySpongeBlock?
    let allBlocks : List Block64 := localBlocks ++ bigSub
    refine ⟨allBlocks, ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hloc | hbig
      · obtain ⟨qr, hqrMem, hqrEq⟩ := List.mem_filterMap.mp hloc
        rcases qr with ⟨q, rep⟩
        cases q with
        | hash ins nout =>
          dsimp only [querySpongeBlock?] at hqrEq
          have hsp := (hrep (.hash ins nout, rep) hqrMem).2
          rcases hcat : ins ++ rep with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3,
            _ | ⟨i4, _ | ⟨i5, _ | ⟨i6, _ | ⟨i7, _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
            simp [hcat] at hqrEq
          cases rest with
          | cons _ _ => simp at hqrEq
          | nil =>
            simp only [Option.some.injEq] at hqrEq
            simp only [hcat, SemSponge] at hsp
            subst hqrEq
            refine TraceQueriedSponge.here hsrc hreg hcl hret hfo hst hrep ⟨ins, nout, rep, hqrMem, ?_⟩
            rw [hcat]
            dsimp only
            rw [← hsp]
        | _ => simp [querySpongeBlock?] at hqrEq
      · obtain ⟨c, hcMem, Lc, ⟨hLcOrig, _⟩, hbLc⟩ := hSubOrig b hbig
        exact TraceQueriedSponge.step hrunsCopy hcMem (hLcOrig b hbLc)
    · refine Derives.mk r0 calls ?_ ?_
      · refine ⟨src, hsrc, hreg, hcl, rs, hret, hfo, hst, hcalls, ?_⟩
        intro qr hqrMem
        have hr0 := hrep qr hqrMem
        rcases qr with ⟨q, rep⟩
        cases q <;> simp only [ReplyOk] at hr0 ⊢
        case read => exact hr0
        case alloc => exact hr0
        case table => exact hr0
        case block => exact hr0
        case hash ins nout =>
          obtain ⟨hl, hr0⟩ := hr0
          refine ⟨hl, ?_⟩
          rcases hcat : ins ++ rep with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3,
            _ | ⟨i4, _ | ⟨i5, _ | ⟨i6, _ | ⟨i7, _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
            simp [hcat, SemSponge] at hr0
          cases rest with
          | cons _ _ => simp at hr0
          | nil =>
            have hInLoc : (i0, i1, i2, i3, i4, i5, i6, i7) ∈ localBlocks := by
              refine List.mem_filterMap.mpr ⟨(.hash ins nout, rep), hqrMem, ?_⟩
              simp [querySpongeBlock?, hcat]
            simp only [ScopedSemSponge]
            exact ⟨List.mem_append_left bigSub hInLoc, hr0⟩
      · intro c hcMem
        obtain ⟨Lc, hLcSub, _, hLcSem⟩ := hSubCov c hcMem
        exact bookSem_mono_sponge
          (fun w hw => by
            rcases w with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3,
              _ | ⟨i4, _ | ⟨i5, _ | ⟨i6, _ | ⟨i7, _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
              simp [ScopedSemSponge] at hw
            cases rest with
            | cons _ _ => simp at hw
            | nil =>
              simp only [ScopedSemSponge] at ⊢
              exact ⟨List.mem_append_right localBlocks (hLcSub _ hw.1), hw.2⟩)
          hLcSem

theorem scopedSemSponge_hash8 {H : Sponge64} {QRun : Block64 → Prop}
    {i0 i1 i2 i3 i4 i5 i6 i7 o0 o1 o2 o3 : BitVec 64}
    (h : ScopedSemSponge H QRun ([i0, i1, i2, i3, i4, i5, i6, i7] ++ [o0, o1, o2, o3])) :
    QRun (i0, i1, i2, i3, i4, i5, i6, i7) ∧
    (o0, o1, o2, o3) = H (i0, i1, i2, i3, i4, i5, i6, i7) :=
  h

theorem scopedSemSponge_hash8_words {H : Sponge64} {QRun : Block64 → Prop}
    {i0 i1 i2 i3 i4 i5 i6 i7 o0 o1 o2 o3 : BitVec 64}
    (h : ScopedSemSponge H QRun ([i0, i1, i2, i3, i4, i5, i6, i7] ++ [o0, o1, o2, o3])) :
    QRun (i0, i1, i2, i3, i4, i5, i6, i7) ∧
    o0 = (H (i0, i1, i2, i3, i4, i5, i6, i7)).1 ∧
    o1 = (H (i0, i1, i2, i3, i4, i5, i6, i7)).2.1 ∧
    o2 = (H (i0, i1, i2, i3, i4, i5, i6, i7)).2.2.1 ∧
    o3 = (H (i0, i1, i2, i3, i4, i5, i6, i7)).2.2.2 := by
  obtain ⟨hq, hd⟩ := scopedSemSponge_hash8 h
  exact ⟨hq, congrArg Prod.fst hd, congrArg (·.2.1) hd, congrArg (·.2.2.1) hd, congrArg (·.2.2.2) hd⟩

theorem hash256_of_words {u v : Hash256}
    (h0 : u.1 = v.1) (h1 : u.2.1 = v.2.1) (h2 : u.2.2.1 = v.2.2.1) (h3 : u.2.2.2 = v.2.2.2) :
    u = v := by
  rcases u with ⟨u0, u1, u2, u3⟩; rcases v with ⟨v0, v1, v2, v3⟩
  dsimp at h0 h1 h2 h3; subst h0 h1 h2 h3; rfl

/-! ## 2. Trace-Scoped Merkle Tree & Climb Soundness (`merkleClimb_sound_on`) -/

/-- The tree of depth `d` whose leaf `i` is `f i`. -/
def merkleOfLeaves (H : Sponge64) : (d : Nat) → (Nat → Hash256) → MerkleTree H d
  | 0, f => .leaf (f 0)
  | d + 1, f => .branch (merkleOfLeaves H d f) (merkleOfLeaves H d fun i => f (2 ^ d + i))

theorem getLeaf_merkleOfLeaves (H : Sponge64) : ∀ (d : Nat) (f : Nat → Hash256) (i : Nat), i < 2 ^ d →
    (merkleOfLeaves H d f).getLeaf i = f i
  | 0, f, i, hi => by
    have h0 : i = 0 := by simpa using hi
    rw [h0]; rfl
  | d + 1, f, i, hi => by
    simp only [merkleOfLeaves, MerkleTree.getLeaf]
    split
    · next h => exact getLeaf_merkleOfLeaves H d f i h
    · next h =>
      rw [getLeaf_merkleOfLeaves H d _ (i - 2 ^ d) (by rw [Nat.pow_succ] at hi; omega)]
      congr 1; omega

/-- All internal pair-compression blocks hashed when forming `tree.root`. -/
def merkleTreeBlocks {H : Sponge64} : {d : Nat} → MerkleTree H d → List Block64
  | 0, .leaf _ => []
  | _ + 1, .branch l r =>
      hashPairBlock l.root r.root :: (merkleTreeBlocks l ++ merkleTreeBlocks r)

/-- All pair-compression blocks hashed along a bottom-up `merkleClimb` path. -/
def merkleClimbBlocks (H : Sponge64) : Hash256 → Nat → List Hash256 → List Block64
  | _, _, [] => []
  | cur, idx, sib :: rest =>
      let blk := if idx % 2 = 0 then hashPairBlock cur sib else hashPairBlock sib cur
      let parent := if idx % 2 = 0 then hashPair H cur sib else hashPair H sib cur
      blk :: merkleClimbBlocks H parent (idx / 2) rest

theorem merkleClimbBlocks_append (H : Sponge64) :
    ∀ (p₁ p₂ : List Hash256) (cur : Hash256) (idx : Nat),
      merkleClimbBlocks H cur idx (p₁ ++ p₂) =
        merkleClimbBlocks H cur idx p₁ ++
          merkleClimbBlocks H (merkleClimb H cur idx p₁) (idx / 2 ^ p₁.length) p₂
  | [], p₂, cur, idx => by simp [merkleClimbBlocks, merkleClimb]
  | sib :: rest, p₂, cur, idx => by
    simp only [List.cons_append, merkleClimbBlocks, merkleClimb, List.length_cons]
    rw [merkleClimbBlocks_append H rest p₂ _ (idx / 2)]
    congr 2
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ rest.length), ← Nat.pow_succ]

theorem merkleClimbBlocks_mask_high (H : Sponge64) :
    ∀ (path : List Hash256) (cur : Hash256) (idx : Nat),
      idx ≥ 2 ^ path.length → idx < 2 ^ (path.length + 1) →
      merkleClimbBlocks H cur (idx - 2 ^ path.length) path = merkleClimbBlocks H cur idx path
  | [], _, _, _, _ => rfl
  | sib :: rest, cur, idx, hge, hlt => by
    simp only [List.length_cons] at hge hlt ⊢
    have hpow : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (rest.length + 1 + 1) = 2 * (2 * 2 ^ rest.length) := by
      rw [Nat.pow_succ, hpow, Nat.mul_comm]
    let k := 2 ^ rest.length
    have hge' : idx ≥ 2 * k := by simpa only [k, hpow] using hge
    have hlt' : idx < 2 * (2 * k) := by simpa only [k, hpow2] using hlt
    have hmod : (idx - 2 ^ (rest.length + 1)) % 2 = idx % 2 := by
      rw [hpow]; change (idx - 2 * k) % 2 = idx % 2; omega
    have hdiv : (idx - 2 ^ (rest.length + 1)) / 2 = idx / 2 - 2 ^ rest.length := by
      rw [hpow]; change (idx - 2 * k) / 2 = idx / 2 - k; omega
    have hge_half : idx / 2 ≥ 2 ^ rest.length := by change idx / 2 ≥ k; omega
    have hlt_half : idx / 2 < 2 ^ (rest.length + 1) := by rw [hpow]; change idx / 2 < 2 * k; omega
    simp only [merkleClimbBlocks, hmod, hdiv]
    congr 1
    exact merkleClimbBlocks_mask_high H rest _ (idx / 2) hge_half hlt_half

private theorem list_snoc_of_ne_nil' {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: zs, _ =>
    let ⟨init, last, h⟩ := list_snoc_of_ne_nil' (y :: zs) (by simp)
    ⟨x :: init, last, by simp [h]⟩

/-- **Trace-Scoped Merkle Opening Soundness (`merkleClimb_sound_on`):**
Assuming `SpongeInjOn H Q` ONLY on `Q` containing `merkleTreeBlocks tree` and
`merkleClimbBlocks H leaf idx path`, an accepted Merkle
path authenticates `leaf = tree.getLeaf idx`. -/
theorem merkleClimb_sound_on {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) :
    ∀ {d : Nat} (tree : MerkleTree H d) (leaf : Hash256) (idx : Nat) (path : List Hash256),
      (∀ b ∈ merkleTreeBlocks tree, Q b) →
      (∀ b ∈ merkleClimbBlocks H leaf idx path, Q b) →
      path.length = d → idx < 2 ^ d → merkleClimb H leaf idx path = tree.root →
      leaf = tree.getLeaf idx
  | 0, .leaf _, leaf, _, path, _, _, hlen, _, heq => by
    cases path with
    | nil => exact heq
    | cons _ _ => simp at hlen
  | d + 1, .branch l r, leaf, idx, path, hQT, hQP, hlen, hidx, heq => by
    have hne : path ≠ [] := by intro hp; rw [hp] at hlen; simp at hlen
    obtain ⟨p₁, topSib, rfl⟩ := list_snoc_of_ne_nil' path hne
    have hp1 : p₁.length = d := by
      simp only [List.length_append, List.length_singleton] at hlen; omega
    rw [merkleClimbBlocks_append, hp1] at hQP
    rw [merkleClimb_append, hp1] at heq
    simp only [merkleClimb, MerkleTree.root, MerkleTree.getLeaf] at heq ⊢
    have hQTreeTop : Q (hashPairBlock l.root r.root) :=
      hQT _ (by simp [merkleTreeBlocks])
    have hQTl : ∀ b ∈ merkleTreeBlocks l, Q b :=
      fun b hb => hQT b (by simp [merkleTreeBlocks, hb])
    have hQTr : ∀ b ∈ merkleTreeBlocks r, Q b :=
      fun b hb => hQT b (by simp [merkleTreeBlocks, hb])
    have hQP1 : ∀ b ∈ merkleClimbBlocks H leaf idx p₁, Q b :=
      fun b hb => hQP b (List.mem_append_left _ hb)
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    by_cases hlt : idx < 2 ^ d
    · have hdiv0 : idx / 2 ^ d = 0 := Nat.div_eq_of_lt hlt
      have hQPTop : Q (hashPairBlock (merkleClimb H leaf idx p₁) topSib) := by
        have hm : hashPairBlock (merkleClimb H leaf idx p₁) topSib ∈
            merkleClimbBlocks H (merkleClimb H leaf idx p₁) (idx / 2 ^ d) [topSib] := by
          simp [merkleClimbBlocks, hdiv0]
        exact hQP _ (List.mem_append_right _ hm)
      simp only [hdiv0, Nat.zero_mod, ↓reduceIte, hlt] at heq ⊢
      have hinj := hH.hashPair_inj hQPTop hQTreeTop heq
      exact merkleClimb_sound_on hH l leaf idx p₁ hQTl hQP1 hp1 hlt hinj.1
    · have hge : 2 ^ d ≤ idx := Nat.le_of_not_lt hlt
      have hsub : idx - 2 ^ d < 2 ^ d := by rw [hpow] at hidx; omega
      have hdiv1 : idx / 2 ^ d = 1 := by
        rw [Nat.div_eq_sub_div hpos hge, Nat.div_eq_of_lt hsub]
      have hQPTop : Q (hashPairBlock topSib (merkleClimb H leaf idx p₁)) := by
        have hm : hashPairBlock topSib (merkleClimb H leaf idx p₁) ∈
            merkleClimbBlocks H (merkleClimb H leaf idx p₁) (idx / 2 ^ d) [topSib] := by
          simp [merkleClimbBlocks, hdiv1]
        exact hQP _ (List.mem_append_right _ hm)
      simp only [hdiv1, show ¬ (1 % 2 = 0) by decide, ↓reduceIte, hlt] at heq ⊢
      have hinj := hH.hashPair_inj hQPTop hQTreeTop heq
      have hge' : idx ≥ 2 ^ p₁.length := by rw [hp1]; exact hge
      have hidx' : idx < 2 ^ (p₁.length + 1) := by rw [hp1]; exact hidx
      have hmask := merkleClimb_mask_high H p₁ leaf idx hge' hidx'
      have hmaskB := merkleClimbBlocks_mask_high H p₁ leaf idx hge' hidx'
      rw [hp1] at hmask hmaskB
      have hQP1' : ∀ b ∈ merkleClimbBlocks H leaf (idx - 2 ^ d) p₁, Q b := by
        rw [hmaskB]; exact hQP1
      exact merkleClimb_sound_on hH r leaf (idx - 2 ^ d) p₁ hQTr hQP1' hp1 hsub (hmask.trans hinj.2)

/-! ## 3. Trace-Scoped `lvlHash` and `exprHash` Injectivity (`exprHash_inj_on`) -/

def lvlHashBlocks (H : Sponge64) : Level → List Block64
  | .zero => [(domLvlNode, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64)]
  | .succ u =>
      let hu := lvlHash H u
      (domLvlNode, 1#64, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, 0#64, 0#64) :: lvlHashBlocks H u
  | .max a b =>
      let hab := hashPair H (lvlHash H a) (lvlHash H b)
      (domLvlNode, 2#64, hab.1, hab.2.1, hab.2.2.1, hab.2.2.2, 0#64, 0#64) ::
        hashPairBlock (lvlHash H a) (lvlHash H b) :: (lvlHashBlocks H a ++ lvlHashBlocks H b)
  | .imax a b =>
      let hab := hashPair H (lvlHash H a) (lvlHash H b)
      (domLvlNode, 3#64, hab.1, hab.2.1, hab.2.2.1, hab.2.2.2, 0#64, 0#64) ::
        hashPairBlock (lvlHash H a) (lvlHash H b) :: (lvlHashBlocks H a ++ lvlHashBlocks H b)
  | .param p => [(domLvlNode, 4#64, BitVec.ofNat 64 p, 0#64, 0#64, 0#64, 0#64, 0#64)]

def lvlListHashBlocks (H : Sponge64) : List Level → List Block64
  | [] => [(domLvlNode, 5#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64)]
  | u :: us =>
      let hp := hashPair H (lvlHash H u) (lvlListHash H us)
      (domLvlNode, 6#64, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64) ::
        hashPairBlock (lvlHash H u) (lvlListHash H us) ::
          (lvlHashBlocks H u ++ lvlListHashBlocks H us)

def exprHashBlocks (H : Sponge64) (env : Env) : Expr → List Block64
  | e@(.bvar i) => [(domExprNode, exprSummaryWord env e, BitVec.ofNat 64 i, 0#64, 0#64, 0#64, 0#64, 0#64)]
  | e@(.fvar x) => [(domExprNode, exprSummaryWord env e, BitVec.ofNat 64 x, 0#64, 0#64, 0#64, 0#64, 0#64)]
  | e@(.sort u) =>
      let hu := lvlHash H u
      (domExprNode, exprSummaryWord env e, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, 0#64, 0#64) ::
        lvlHashBlocks H u
  | e@(.const c us) =>
      let hus := lvlListHash H us
      (domExprNode, exprSummaryWord env e, BitVec.ofNat 64 c, BitVec.ofNat 64 us.length,
        hus.1, hus.2.1, hus.2.2.1, hus.2.2.2) :: lvlListHashBlocks H us
  | e@(.app f a) =>
      let hp := hashPair H (exprHash H env f) (exprHash H env a)
      (domExprNode, exprSummaryWord env e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64) ::
        hashPairBlock (exprHash H env f) (exprHash H env a) ::
          (exprHashBlocks H env f ++ exprHashBlocks H env a)
  | e@(.lam ty b) =>
      let hp := hashPair H (exprHash H env ty) (exprHash H env b)
      (domExprNode, exprSummaryWord env e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64) ::
        hashPairBlock (exprHash H env ty) (exprHash H env b) ::
          (exprHashBlocks H env ty ++ exprHashBlocks H env b)
  | e@(.forallE ty b) =>
      let hp := hashPair H (exprHash H env ty) (exprHash H env b)
      (domExprNode, exprSummaryWord env e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64) ::
        hashPairBlock (exprHash H env ty) (exprHash H env b) ::
          (exprHashBlocks H env ty ++ exprHashBlocks H env b)
  | e@(.letE ty v b) =>
      let htv := hashPair H (exprHash H env ty) (exprHash H env v)
      let hp := hashPair H htv (exprHash H env b)
      (domExprNode, exprSummaryWord env e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64) ::
        hashPairBlock htv (exprHash H env b) ::
        hashPairBlock (exprHash H env ty) (exprHash H env v) ::
          (exprHashBlocks H env ty ++ exprHashBlocks H env v ++ exprHashBlocks H env b)
  | e@(.lit (.natVal n)) =>
      [(domExprNode, exprSummaryWord env e, BitVec.ofNat 64 n, 0#64, 0#64, 0#64, 0#64, 0#64)]
  | e@(.proj s idx x) =>
      let hx := exprHash H env x
      (domExprNode, exprSummaryWord env e, BitVec.ofNat 64 s, BitVec.ofNat 64 idx,
        hx.1, hx.2.1, hx.2.2.1, hx.2.2.2) :: exprHashBlocks H env x

private def lvlTopBlock (H : Sponge64) : Level → Block64
  | .zero => (domLvlNode, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64)
  | .succ u =>
      let hu := lvlHash H u
      (domLvlNode, 1#64, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, 0#64, 0#64)
  | .max a b =>
      let hab := hashPair H (lvlHash H a) (lvlHash H b)
      (domLvlNode, 2#64, hab.1, hab.2.1, hab.2.2.1, hab.2.2.2, 0#64, 0#64)
  | .imax a b =>
      let hab := hashPair H (lvlHash H a) (lvlHash H b)
      (domLvlNode, 3#64, hab.1, hab.2.1, hab.2.2.1, hab.2.2.2, 0#64, 0#64)
  | .param p => (domLvlNode, 4#64, BitVec.ofNat 64 p, 0#64, 0#64, 0#64, 0#64, 0#64)

private def lvlTag : Level → Nat
  | .zero => 0 | .succ _ => 1 | .max _ _ => 2 | .imax _ _ => 3 | .param _ => 4

private theorem lvlTopBlock_spec (H : Sponge64) (l : Level) :
    H (lvlTopBlock H l) = lvlHash H l ∧
    lvlTopBlock H l ∈ lvlHashBlocks H l ∧
    (lvlTopBlock H l).2.1 = BitVec.ofNat 64 (lvlTag l) := by
  cases l <;> simp [lvlTopBlock, lvlHash, lvlHashBlocks, lvlTag]

private theorem lvlHash_tag_eq_on {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q)
    {l₁ l₂ : Level}
    (hQ1 : ∀ b ∈ lvlHashBlocks H l₁, Q b)
    (hQ2 : ∀ b ∈ lvlHashBlocks H l₂, Q b)
    (heq : lvlHash H l₁ = lvlHash H l₂) : lvlTag l₁ = lvlTag l₂ := by
  have s1 := lvlTopBlock_spec H l₁
  have s2 := lvlTopBlock_spec H l₂
  rw [← s1.1, ← s2.1] at heq
  have hB := hH _ _ (hQ1 _ s1.2.1) (hQ2 _ s2.2.1) heq
  have hw : BitVec.ofNat 64 (lvlTag l₁) = BitVec.ofNat 64 (lvlTag l₂) := by
    rw [← s1.2.2, ← s2.2.2]
    exact (block64_eq hB).2.1
  have ht1 : lvlTag l₁ < 2 ^ 64 := by cases l₁ <;> simp [lvlTag]
  have ht2 : lvlTag l₂ < 2 ^ 64 := by cases l₂ <;> simp [lvlTag]
  have hn := congrArg BitVec.toNat hw
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at hn
  exact hn

theorem lvlHash_inj_on {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) :
    ∀ {l₁ l₂ : Level},
      (∀ b ∈ lvlHashBlocks H l₁, Q b) →
      (∀ b ∈ lvlHashBlocks H l₂, Q b) →
      levelBounded64 l₁ → levelBounded64 l₂ →
      lvlHash H l₁ = lvlHash H l₂ → l₁ = l₂
  | .zero, .zero, _, _, _, _, _ => rfl
  | .succ u₁, .succ u₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [lvlHashBlocks])) (hQ2 _ (by simp [lvlHashBlocks])) heq
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq hB
    exact congrArg Level.succ (lvlHash_inj_on hH
      (fun b hb => hQ1 b (by simp [lvlHashBlocks, hb]))
      (fun b hb => hQ2 b (by simp [lvlHashBlocks, hb]))
      hb1 hb2 (hash256_of_words h2 h3 h4 h5))
  | .max a₁ b₁, .max a₂ b₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [lvlHashBlocks])) (hQ2 _ (by simp [lvlHashBlocks])) heq
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq hB
    obtain ⟨ha, hb⟩ := hH.hashPair_inj
      (hQ1 _ (by simp [lvlHashBlocks])) (hQ2 _ (by simp [lvlHashBlocks]))
      (hash256_of_words h2 h3 h4 h5)
    rw [lvlHash_inj_on hH (fun b h => hQ1 b (by simp [lvlHashBlocks, h]))
          (fun b h => hQ2 b (by simp [lvlHashBlocks, h])) hb1.1 hb2.1 ha,
        lvlHash_inj_on hH (fun b h => hQ1 b (by simp [lvlHashBlocks, h]))
          (fun b h => hQ2 b (by simp [lvlHashBlocks, h])) hb1.2 hb2.2 hb]
  | .imax a₁ b₁, .imax a₂ b₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [lvlHashBlocks])) (hQ2 _ (by simp [lvlHashBlocks])) heq
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq hB
    obtain ⟨ha, hb⟩ := hH.hashPair_inj
      (hQ1 _ (by simp [lvlHashBlocks])) (hQ2 _ (by simp [lvlHashBlocks]))
      (hash256_of_words h2 h3 h4 h5)
    rw [lvlHash_inj_on hH (fun b h => hQ1 b (by simp [lvlHashBlocks, h]))
          (fun b h => hQ2 b (by simp [lvlHashBlocks, h])) hb1.1 hb2.1 ha,
        lvlHash_inj_on hH (fun b h => hQ1 b (by simp [lvlHashBlocks, h]))
          (fun b h => hQ2 b (by simp [lvlHashBlocks, h])) hb1.2 hb2.2 hb]
  | .param p₁, .param p₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [lvlHashBlocks])) (hQ2 _ (by simp [lvlHashBlocks])) heq
    obtain ⟨_, _, h2, _, _, _, _, _⟩ := block64_eq hB
    have hp := congrArg BitVec.toNat h2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hp
    exact congrArg Level.param hp
  | .zero, .succ _, hQ1, hQ2, _, _, heq | .zero, .max _ _, hQ1, hQ2, _, _, heq
  | .zero, .imax _ _, hQ1, hQ2, _, _, heq | .zero, .param _, hQ1, hQ2, _, _, heq
  | .succ _, .zero, hQ1, hQ2, _, _, heq | .succ _, .max _ _, hQ1, hQ2, _, _, heq
  | .succ _, .imax _ _, hQ1, hQ2, _, _, heq | .succ _, .param _, hQ1, hQ2, _, _, heq
  | .max _ _, .zero, hQ1, hQ2, _, _, heq | .max _ _, .succ _, hQ1, hQ2, _, _, heq
  | .max _ _, .imax _ _, hQ1, hQ2, _, _, heq | .max _ _, .param _, hQ1, hQ2, _, _, heq
  | .imax _ _, .zero, hQ1, hQ2, _, _, heq | .imax _ _, .succ _, hQ1, hQ2, _, _, heq
  | .imax _ _, .max _ _, hQ1, hQ2, _, _, heq | .imax _ _, .param _, hQ1, hQ2, _, _, heq
  | .param _, .zero, hQ1, hQ2, _, _, heq | .param _, .succ _, hQ1, hQ2, _, _, heq
  | .param _, .max _ _, hQ1, hQ2, _, _, heq | .param _, .imax _ _, hQ1, hQ2, _, _, heq => by
    have ht := lvlHash_tag_eq_on hH hQ1 hQ2 heq
    simp [lvlTag] at ht

theorem lvlListHash_inj_on {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) :
    ∀ {us₁ us₂ : List Level},
      (∀ b ∈ lvlListHashBlocks H us₁, Q b) →
      (∀ b ∈ lvlListHashBlocks H us₂, Q b) →
      (∀ u ∈ us₁, levelBounded64 u) → (∀ u ∈ us₂, levelBounded64 u) →
      lvlListHash H us₁ = lvlListHash H us₂ → us₁ = us₂
  | [], [], _, _, _, _, _ => rfl
  | u₁ :: us₁, u₂ :: us₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [lvlListHashBlocks])) (hQ2 _ (by simp [lvlListHashBlocks])) heq
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq hB
    obtain ⟨hu, hus⟩ := hH.hashPair_inj
      (hQ1 _ (by simp [lvlListHashBlocks])) (hQ2 _ (by simp [lvlListHashBlocks]))
      (hash256_of_words h2 h3 h4 h5)
    rw [lvlHash_inj_on hH (fun b h => hQ1 b (by simp [lvlListHashBlocks, h]))
          (fun b h => hQ2 b (by simp [lvlListHashBlocks, h]))
          (hb1 _ List.mem_cons_self) (hb2 _ List.mem_cons_self) hu,
        lvlListHash_inj_on hH (fun b h => hQ1 b (by simp [lvlListHashBlocks, h]))
          (fun b h => hQ2 b (by simp [lvlListHashBlocks, h]))
          (fun u h => hb1 u (List.mem_cons_of_mem _ h))
          (fun u h => hb2 u (List.mem_cons_of_mem _ h)) hus]
  | [], _ :: _, hQ1, hQ2, _, _, heq | _ :: _, [], hQ1, hQ2, _, _, heq => by
    dsimp only [lvlListHash] at heq
    have hB := hH _ _ (hQ1 _ (by simp [lvlListHashBlocks])) (hQ2 _ (by simp [lvlListHashBlocks])) heq
    obtain ⟨_, h1, _, _, _, _, _, _⟩ := block64_eq hB
    dsimp only at h1
    exact absurd h1 (by decide)

private def exprTopBlock (H : Sponge64) (env : Env) : Expr → Block64
  | e@(.bvar i) => (domExprNode, exprSummaryWord env e, BitVec.ofNat 64 i, 0#64, 0#64, 0#64, 0#64, 0#64)
  | e@(.fvar x) => (domExprNode, exprSummaryWord env e, BitVec.ofNat 64 x, 0#64, 0#64, 0#64, 0#64, 0#64)
  | e@(.sort u) =>
      let hu := lvlHash H u
      (domExprNode, exprSummaryWord env e, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, 0#64, 0#64)
  | e@(.const c us) =>
      let hus := lvlListHash H us
      (domExprNode, exprSummaryWord env e, BitVec.ofNat 64 c, BitVec.ofNat 64 us.length,
        hus.1, hus.2.1, hus.2.2.1, hus.2.2.2)
  | e@(.app f a) =>
      let hp := hashPair H (exprHash H env f) (exprHash H env a)
      (domExprNode, exprSummaryWord env e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64)
  | e@(.lam ty b) =>
      let hp := hashPair H (exprHash H env ty) (exprHash H env b)
      (domExprNode, exprSummaryWord env e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64)
  | e@(.forallE ty b) =>
      let hp := hashPair H (exprHash H env ty) (exprHash H env b)
      (domExprNode, exprSummaryWord env e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64)
  | e@(.letE ty v b) =>
      let htv := hashPair H (exprHash H env ty) (exprHash H env v)
      let hp := hashPair H htv (exprHash H env b)
      (domExprNode, exprSummaryWord env e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64)
  | e@(.lit (.natVal n)) =>
      (domExprNode, exprSummaryWord env e, BitVec.ofNat 64 n, 0#64, 0#64, 0#64, 0#64, 0#64)
  | e@(.proj s idx x) =>
      let hx := exprHash H env x
      (domExprNode, exprSummaryWord env e, BitVec.ofNat 64 s, BitVec.ofNat 64 idx,
        hx.1, hx.2.1, hx.2.2.1, hx.2.2.2)

private theorem exprTopBlock_spec (H : Sponge64) (env : Env) (e : Expr) :
    H (exprTopBlock H env e) = exprHash H env e ∧
    exprTopBlock H env e ∈ exprHashBlocks H env e ∧
    (exprTopBlock H env e).2.1 = exprSummaryWord env e := by
  cases e with
  | lit l => cases l; simp [exprTopBlock, exprHash, exprHashBlocks]
  | _ => simp [exprTopBlock, exprHash, exprHashBlocks]

private theorem exprHash_tag_eq_on {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q)
    (env : Env) {e₁ e₂ : Expr}
    (hQ1 : ∀ b ∈ exprHashBlocks H env e₁, Q b)
    (hQ2 : ∀ b ∈ exprHashBlocks H env e₂, Q b)
    (heq : exprHash H env e₁ = exprHash H env e₂) : exprTag e₁ = exprTag e₂ := by
  have s1 := exprTopBlock_spec H env e₁
  have s2 := exprTopBlock_spec H env e₂
  rw [← s1.1, ← s2.1] at heq
  have hB := hH _ _ (hQ1 _ s1.2.1) (hQ2 _ s2.2.1) heq
  have hw : exprSummaryWord env e₁ = exprSummaryWord env e₂ := by
    rw [← s1.2.2, ← s2.2.2]
    exact (block64_eq hB).2.1
  have := congrArg (fun w : BitVec 64 => w.toNat % 256) hw
  simpa only [exprSummaryWord_tag_mod] using this

/-- **Trace-Scoped `exprHash` Injectivity (`exprHash_inj_on`):**
Assuming `SpongeInjOn H Q` ONLY on `exprHashBlocks H env e₁` and `exprHashBlocks H env e₂`,
`exprHash H env e₁ = exprHash H env e₂` implies `e₁ = e₂`. -/
theorem exprHash_inj_on {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) (env : Env) :
    ∀ {e₁ e₂ : Expr},
      (∀ b ∈ exprHashBlocks H env e₁, Q b) →
      (∀ b ∈ exprHashBlocks H env e₂, Q b) →
      exprBounded64 e₁ → exprBounded64 e₂ →
      exprHash H env e₁ = exprHash H env e₂ → e₁ = e₂
  | .bvar i₁, .bvar i₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks])) heq
    have hn := congrArg BitVec.toNat (block64_eq hB).2.2.1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hn
    exact congrArg Expr.bvar hn
  | .fvar x₁, .fvar x₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks])) heq
    have hn := congrArg BitVec.toNat (block64_eq hB).2.2.1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hn
    exact congrArg Expr.fvar hn
  | .sort u₁, .sort u₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks])) heq
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq hB
    exact congrArg Expr.sort (lvlHash_inj_on hH
      (fun b h => hQ1 b (by simp [exprHashBlocks, h]))
      (fun b h => hQ2 b (by simp [exprHashBlocks, h]))
      hb1 hb2 (hash256_of_words h2 h3 h4 h5))
  | .const c₁ us₁, .const c₂ us₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks])) heq
    obtain ⟨_, _, h2, _, h4, h5, h6, h7⟩ := block64_eq hB
    have hc := congrArg BitVec.toNat h2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1.1, Nat.mod_eq_of_lt hb2.1] at hc
    rw [hc, lvlListHash_inj_on hH
      (fun b h => hQ1 b (by simp [exprHashBlocks, h]))
      (fun b h => hQ2 b (by simp [exprHashBlocks, h]))
      hb1.2 hb2.2 (hash256_of_words h4 h5 h6 h7)]
  | .app f₁ a₁, .app f₂ a₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks])) heq
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq hB
    obtain ⟨hf, ha⟩ := hH.hashPair_inj
      (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks]))
      (hash256_of_words h2 h3 h4 h5)
    rw [exprHash_inj_on hH env (fun b h => hQ1 b (by simp [exprHashBlocks, h]))
          (fun b h => hQ2 b (by simp [exprHashBlocks, h])) hb1.1 hb2.1 hf,
        exprHash_inj_on hH env (fun b h => hQ1 b (by simp [exprHashBlocks, h]))
          (fun b h => hQ2 b (by simp [exprHashBlocks, h])) hb1.2 hb2.2 ha]
  | .lam t₁ b₁, .lam t₂ b₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks])) heq
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq hB
    obtain ⟨ht, hb⟩ := hH.hashPair_inj
      (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks]))
      (hash256_of_words h2 h3 h4 h5)
    rw [exprHash_inj_on hH env (fun b h => hQ1 b (by simp [exprHashBlocks, h]))
          (fun b h => hQ2 b (by simp [exprHashBlocks, h])) hb1.1 hb2.1 ht,
        exprHash_inj_on hH env (fun b h => hQ1 b (by simp [exprHashBlocks, h]))
          (fun b h => hQ2 b (by simp [exprHashBlocks, h])) hb1.2 hb2.2 hb]
  | .forallE t₁ b₁, .forallE t₂ b₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks])) heq
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq hB
    obtain ⟨ht, hb⟩ := hH.hashPair_inj
      (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks]))
      (hash256_of_words h2 h3 h4 h5)
    rw [exprHash_inj_on hH env (fun b h => hQ1 b (by simp [exprHashBlocks, h]))
          (fun b h => hQ2 b (by simp [exprHashBlocks, h])) hb1.1 hb2.1 ht,
        exprHash_inj_on hH env (fun b h => hQ1 b (by simp [exprHashBlocks, h]))
          (fun b h => hQ2 b (by simp [exprHashBlocks, h])) hb1.2 hb2.2 hb]
  | .letE t₁ v₁ b₁, .letE t₂ v₂ b₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks])) heq
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq hB
    obtain ⟨htv, hb⟩ := hH.hashPair_inj
      (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks]))
      (hash256_of_words h2 h3 h4 h5)
    obtain ⟨ht, hv⟩ := hH.hashPair_inj
      (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks])) htv
    rw [exprHash_inj_on hH env (fun b h => hQ1 b (by simp [exprHashBlocks, h]))
          (fun b h => hQ2 b (by simp [exprHashBlocks, h])) hb1.1 hb2.1 ht,
        exprHash_inj_on hH env (fun b h => hQ1 b (by simp [exprHashBlocks, h]))
          (fun b h => hQ2 b (by simp [exprHashBlocks, h])) hb1.2.1 hb2.2.1 hv,
        exprHash_inj_on hH env (fun b h => hQ1 b (by simp [exprHashBlocks, h]))
          (fun b h => hQ2 b (by simp [exprHashBlocks, h])) hb1.2.2 hb2.2.2 hb]
  | .lit (.natVal n₁), .lit (.natVal n₂), hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks])) heq
    have hn := congrArg BitVec.toNat (block64_eq hB).2.2.1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hn
    exact congrArg (fun k => Expr.lit (.natVal k)) hn
  | .proj s₁ i₁ x₁, .proj s₂ i₂ x₂, hQ1, hQ2, hb1, hb2, heq => by
    have hB := hH _ _ (hQ1 _ (by simp [exprHashBlocks])) (hQ2 _ (by simp [exprHashBlocks])) heq
    obtain ⟨_, _, h2, h3, h4, h5, h6, h7⟩ := block64_eq hB
    have hs := congrArg BitVec.toNat h2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1.1, Nat.mod_eq_of_lt hb2.1] at hs
    have hi := congrArg BitVec.toNat h3
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1.2.1, Nat.mod_eq_of_lt hb2.2.1] at hi
    rw [hs, hi, exprHash_inj_on hH env
      (fun b h => hQ1 b (by simp [exprHashBlocks, h]))
      (fun b h => hQ2 b (by simp [exprHashBlocks, h]))
      hb1.2.2 hb2.2.2 (hash256_of_words h4 h5 h6 h7)]
  | .bvar _, .fvar _, hQ1, hQ2, _, _, heq | .bvar _, .sort _, hQ1, hQ2, _, _, heq
  | .bvar _, .const _ _, hQ1, hQ2, _, _, heq | .bvar _, .app _ _, hQ1, hQ2, _, _, heq
  | .bvar _, .lam _ _, hQ1, hQ2, _, _, heq | .bvar _, .forallE _ _, hQ1, hQ2, _, _, heq
  | .bvar _, .letE _ _ _, hQ1, hQ2, _, _, heq | .bvar _, .lit _, hQ1, hQ2, _, _, heq
  | .bvar _, .proj _ _ _, hQ1, hQ2, _, _, heq
  | .fvar _, .bvar _, hQ1, hQ2, _, _, heq | .fvar _, .sort _, hQ1, hQ2, _, _, heq
  | .fvar _, .const _ _, hQ1, hQ2, _, _, heq | .fvar _, .app _ _, hQ1, hQ2, _, _, heq
  | .fvar _, .lam _ _, hQ1, hQ2, _, _, heq | .fvar _, .forallE _ _, hQ1, hQ2, _, _, heq
  | .fvar _, .letE _ _ _, hQ1, hQ2, _, _, heq | .fvar _, .lit _, hQ1, hQ2, _, _, heq
  | .fvar _, .proj _ _ _, hQ1, hQ2, _, _, heq
  | .sort _, .bvar _, hQ1, hQ2, _, _, heq | .sort _, .fvar _, hQ1, hQ2, _, _, heq
  | .sort _, .const _ _, hQ1, hQ2, _, _, heq | .sort _, .app _ _, hQ1, hQ2, _, _, heq
  | .sort _, .lam _ _, hQ1, hQ2, _, _, heq | .sort _, .forallE _ _, hQ1, hQ2, _, _, heq
  | .sort _, .letE _ _ _, hQ1, hQ2, _, _, heq | .sort _, .lit _, hQ1, hQ2, _, _, heq
  | .sort _, .proj _ _ _, hQ1, hQ2, _, _, heq
  | .const _ _, .bvar _, hQ1, hQ2, _, _, heq | .const _ _, .fvar _, hQ1, hQ2, _, _, heq
  | .const _ _, .sort _, hQ1, hQ2, _, _, heq | .const _ _, .app _ _, hQ1, hQ2, _, _, heq
  | .const _ _, .lam _ _, hQ1, hQ2, _, _, heq | .const _ _, .forallE _ _, hQ1, hQ2, _, _, heq
  | .const _ _, .letE _ _ _, hQ1, hQ2, _, _, heq | .const _ _, .lit _, hQ1, hQ2, _, _, heq
  | .const _ _, .proj _ _ _, hQ1, hQ2, _, _, heq
  | .app _ _, .bvar _, hQ1, hQ2, _, _, heq | .app _ _, .fvar _, hQ1, hQ2, _, _, heq
  | .app _ _, .sort _, hQ1, hQ2, _, _, heq | .app _ _, .const _ _, hQ1, hQ2, _, _, heq
  | .app _ _, .lam _ _, hQ1, hQ2, _, _, heq | .app _ _, .forallE _ _, hQ1, hQ2, _, _, heq
  | .app _ _, .letE _ _ _, hQ1, hQ2, _, _, heq | .app _ _, .lit _, hQ1, hQ2, _, _, heq
  | .app _ _, .proj _ _ _, hQ1, hQ2, _, _, heq
  | .lam _ _, .bvar _, hQ1, hQ2, _, _, heq | .lam _ _, .fvar _, hQ1, hQ2, _, _, heq
  | .lam _ _, .sort _, hQ1, hQ2, _, _, heq | .lam _ _, .const _ _, hQ1, hQ2, _, _, heq
  | .lam _ _, .app _ _, hQ1, hQ2, _, _, heq | .lam _ _, .forallE _ _, hQ1, hQ2, _, _, heq
  | .lam _ _, .letE _ _ _, hQ1, hQ2, _, _, heq | .lam _ _, .lit _, hQ1, hQ2, _, _, heq
  | .lam _ _, .proj _ _ _, hQ1, hQ2, _, _, heq
  | .forallE _ _, .bvar _, hQ1, hQ2, _, _, heq | .forallE _ _, .fvar _, hQ1, hQ2, _, _, heq
  | .forallE _ _, .sort _, hQ1, hQ2, _, _, heq | .forallE _ _, .const _ _, hQ1, hQ2, _, _, heq
  | .forallE _ _, .app _ _, hQ1, hQ2, _, _, heq | .forallE _ _, .lam _ _, hQ1, hQ2, _, _, heq
  | .forallE _ _, .letE _ _ _, hQ1, hQ2, _, _, heq | .forallE _ _, .lit _, hQ1, hQ2, _, _, heq
  | .forallE _ _, .proj _ _ _, hQ1, hQ2, _, _, heq
  | .letE _ _ _, .bvar _, hQ1, hQ2, _, _, heq | .letE _ _ _, .fvar _, hQ1, hQ2, _, _, heq
  | .letE _ _ _, .sort _, hQ1, hQ2, _, _, heq | .letE _ _ _, .const _ _, hQ1, hQ2, _, _, heq
  | .letE _ _ _, .app _ _, hQ1, hQ2, _, _, heq | .letE _ _ _, .lam _ _, hQ1, hQ2, _, _, heq
  | .letE _ _ _, .forallE _ _, hQ1, hQ2, _, _, heq | .letE _ _ _, .lit _, hQ1, hQ2, _, _, heq
  | .letE _ _ _, .proj _ _ _, hQ1, hQ2, _, _, heq
  | .lit _, .bvar _, hQ1, hQ2, _, _, heq | .lit _, .fvar _, hQ1, hQ2, _, _, heq
  | .lit _, .sort _, hQ1, hQ2, _, _, heq | .lit _, .const _ _, hQ1, hQ2, _, _, heq
  | .lit _, .app _ _, hQ1, hQ2, _, _, heq | .lit _, .lam _ _, hQ1, hQ2, _, _, heq
  | .lit _, .forallE _ _, hQ1, hQ2, _, _, heq | .lit _, .letE _ _ _, hQ1, hQ2, _, _, heq
  | .lit _, .proj _ _ _, hQ1, hQ2, _, _, heq
  | .proj _ _ _, .bvar _, hQ1, hQ2, _, _, heq | .proj _ _ _, .fvar _, hQ1, hQ2, _, _, heq
  | .proj _ _ _, .sort _, hQ1, hQ2, _, _, heq | .proj _ _ _, .const _ _, hQ1, hQ2, _, _, heq
  | .proj _ _ _, .app _ _, hQ1, hQ2, _, _, heq | .proj _ _ _, .lam _ _, hQ1, hQ2, _, _, heq
  | .proj _ _ _, .forallE _ _, hQ1, hQ2, _, _, heq | .proj _ _ _, .letE _ _ _, hQ1, hQ2, _, _, heq
  | .proj _ _ _, .lit _, hQ1, hQ2, _, _, heq => by
    have ht := exprHash_tag_eq_on hH env hQ1 hQ2 heq
    simp [exprTag] at ht

/-! ## 4. Adversarial `[C-07]` Odd-Pointer Allocation Tooth -/

/-- **`[C-07]` Adversarial Negative Tooth (`tooth_c07_odd_hashAlloc_addK_forges_merkle_root`):**
Demonstrates why `zlMerkleOpenSrc` MUST address the second cell of `reqPtr ← SP.hashAlloc ...`
at `reqPtr ^^^ 1#64` (as patched in `SemVmBook.lean:942`) rather than `reqPtr + 1#64`:
because `SemVm`'s `ReplyOk (.alloc [c0, c1], [p])` constrains `mem p = c0` and `mem (p ^^^ 1#64) = c1`
without restricting `p` to even addresses, an odd oracle pointer `p = 1#64` places the true
`HolTheoryRoot` / `EnvRoot` pointer `trueRootPtr` at `p ^^^ 1#64 = 0#64` while an unpatched
`p + 1#64 = 2#64` reads an arbitrary attacker-chosen `forgedRootPtr ≠ trueRootPtr` with zero
sponge collision! -/
theorem tooth_c07_odd_hashAlloc_addK_forges_merkle_root
    (H : Sponge64) (di axPath trueRootPtr forgedRootPtr : BitVec 64)
    (hForge : forgedRootPtr ≠ trueRootPtr) :
    ∃ (mem : Heap) (reqPtr : BitVec 64),
      ReplyOk mem (SemSponge H) (.alloc [(di, axPath), (trueRootPtr, 0#64)], [reqPtr]) ∧
      (mem (reqPtr ^^^ 1#64)).1 = trueRootPtr ∧
      (mem (reqPtr + 1#64)).1 = forgedRootPtr ∧
      (mem (reqPtr + 1#64)).1 ≠ trueRootPtr := by
  let mem : Heap := fun addr =>
    if addr = 1#64 then (di, axPath)
    else if addr = 0#64 then (trueRootPtr, 0#64)
    else (forgedRootPtr, 0#64)
  refine ⟨mem, 1#64, ?_, rfl, rfl, hForge⟩
  refine ⟨1#64, rfl, ?_⟩
  intro i c hc
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc; rfl
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc; rfl
  | _ + 2 =>
    simp at hc

/-- Extracts the return wire of a `CallOk` hypothesis without referencing auto-generated wire indices. -/
def callRetWire {CallOk : SRec → Prop} {r : SRec} (_ : CallOk r) : BitVec 64 := r.ret

section HypSimpElab
open Lean Meta Elab Tactic

/-- Simplifies all propositional/non-`let` hypotheses in `LocalContext` without touching the goal `⊢`. -/
elab "sop_simp_hyps" "[" hs:Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut hyps : Array Ident := #[]
  for decl in lctx do
    if !decl.isImplementationDetail && !decl.isLet && !decl.userName.hasMacroScopes then
      let nm := decl.userName
      if nm != `mem && nm != `sponge && nm != `CallOk && nm != `hok && nm != `hlog then
        hyps := hyps.push (mkIdent nm)
  for h in hyps do
    evalTactic (← `(tactic| try simp [$hs,*] at $h:ident))

private def tryInstancesAssumption (goal : MVarId) (zetaOn : Bool) : MetaM Bool :=
  goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    let lctx ← getLCtx
    for decl in lctx do
      if !decl.isImplementationDetail && !decl.isLet then
        let ok ← observing? do
          let eq ← withConfig (fun cfg =>
            { cfg with zeta := zetaOn, zetaDelta := zetaOn, transparency := .instances }) do
            isDefEq decl.type tgt
          unless eq do throwError "mismatch"
          goal.assign (mkFVar decl.fvarId)
        if ok.isSome then return true
    return false

private def tryInstancesSymmAssumption (goal : MVarId) (zetaOn : Bool) : MetaM Bool :=
  goal.withContext do
    let tgt := (← instantiateMVars (← goal.getType)).consumeMData
    unless tgt.isAppOfArity ``Eq 3 do return false
    let tArgs := tgt.getAppArgs
    let eqTy := tArgs[0]!
    let lhs := tArgs[1]!
    let rhs := tArgs[2]!
    let lctx ← getLCtx
    for decl in lctx do
      if !decl.isImplementationDetail && !decl.isLet then
        let dTy := decl.type.consumeMData
        if dTy.isAppOfArity ``Eq 3 then
          let dArgs := dTy.getAppArgs
          let ok ← observing? do
            let eq ← withConfig (fun cfg =>
              { cfg with zeta := zetaOn, zetaDelta := zetaOn, transparency := .instances }) do
              pure ((← isDefEq dArgs[0]! eqTy) && (← isDefEq dArgs[1]! rhs) && (← isDefEq dArgs[2]! lhs))
            unless eq do throwError "mismatch"
            let pf ← mkEqSymm (mkFVar decl.fvarId)
            goal.assign pf
          if ok.isSome then return true
    return false

/-- Fast `.instances`-transparency `assumption` override preventing 64-bit `Nat.bitwise` unfolding
when scanning `BitVec 64` SSA contexts (`‹...›` and `assumption`), with safe fallback when `.default`
definitions need unfolding. -/
scoped elab_rules : tactic
  | `(tactic| assumption) => withMainContext do
    let goal ← getMainGoal
    if (← tryInstancesAssumption goal false) then
      replaceMainGoal []
    else if (← tryInstancesAssumption goal true) then
      replaceMainGoal []
    else
      goal.assumption
      replaceMainGoal []

/-- Fast `.instances`-transparency closer matching either `h : P` directly or `(h : b = a).symm`. -/
elab "sop_close" : tactic => withMainContext do
  let goal ← getMainGoal
  if (← tryInstancesAssumption goal false) then replaceMainGoal []
  else if (← tryInstancesSymmAssumption goal false) then replaceMainGoal []
  else if (← tryInstancesAssumption goal true) then replaceMainGoal []
  else if (← tryInstancesSymmAssumption goal true) then replaceMainGoal []
  else throwError "sop_close: no matching or symmetric hypothesis in LocalContext"

end HypSimpElab

/-! ## Packed arguments, and guards read as propositions -/

/-- Bit `i` of a 64-bit literal below `2 ^ i` is clear. -/
theorem getLsbD_ofNat_false_of_lt {n i : Nat} (hi : i < 64) (h : n < 2 ^ i) :
    (BitVec.ofNat 64 n).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_lt_two_pow h]

/-- Bit `i` of the low-`k`-bit mask. -/
theorem getLsbD_mask_pow2 (k i : Nat) (_hk : k ≤ 64) (hi : i < 64) :
    (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

/-- The three fields of a word `kind | depth << 8 | base << 16`. -/
theorem pack_kind_depth_base (kind depth baseIdx : Nat)
    (hk : kind < 4) (hd : depth < 30) (hb : baseIdx < 2 ^ 31) :
    let a0 := (BitVec.ofNat 64 kind ||| ((BitVec.ofNat 64 depth) <<< 8)) ||| ((BitVec.ofNat 64 baseIdx) <<< 16)
    (a0 &&& 0xFF#64) = BitVec.ofNat 64 kind ∧
    ((a0 >>> 8) &&& 0xFF#64) = BitVec.ofNat 64 depth ∧
    ((a0 >>> 16) &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 baseIdx := by
  dsimp only
  have hm8 : (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) := by decide
  have hm32 : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm8]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      getLsbD_mask_pow2 8 i (by decide) hi, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have h16 : i < 16 := by omega
      simp [h8, h16]
    · have hpow : 4 < 2 ^ i :=
        Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [getLsbD_ofNat_false_of_lt hi (Nat.lt_trans hk hpow)]
      simp [h8]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm8]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, getLsbD_mask_pow2 8 i (by decide) hi]
    by_cases h8 : i < 8
    · have h8i : 8 + i < 64 := by omega
      have hge8 : ¬ (8 + i < 8) := by omega
      have hlt16 : 8 + i < 16 := by omega
      have hpow8 : 4 < 2 ^ (8 + i) :=
        Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [getLsbD_ofNat_false_of_lt h8i (Nat.lt_trans hk hpow8)]
      simp [h8, h8i, hge8, hlt16]
    · have hpow : 30 < 2 ^ i :=
        Nat.lt_of_lt_of_le (by decide : 30 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [getLsbD_ofNat_false_of_lt hi (Nat.lt_trans hd hpow)]
      simp [h8]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm32]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, getLsbD_mask_pow2 32 i (by decide) hi]
    by_cases h32 : i < 32
    · have h16i : 16 + i < 64 := by omega
      have hge8 : ¬ (16 + i < 8) := by omega
      have hge16 : ¬ (16 + i < 16) := by omega
      have hpow16 : 4 < 2 ^ (16 + i) :=
        Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 16) (Nat.pow_le_pow_right (by decide) (by omega))
      have hpowD : 30 < 2 ^ (8 + i) :=
        Nat.lt_of_lt_of_le (by decide : 30 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      have hSub8 : 16 + i - 8 = 8 + i := by omega
      rw [getLsbD_ofNat_false_of_lt h16i (Nat.lt_trans hk hpow16), hSub8,
          getLsbD_ofNat_false_of_lt (by omega) (Nat.lt_trans hd hpowD)]
      simp [h32, h16i, hge8, hge16]
    · have hpow : 2 ^ 31 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [getLsbD_ofNat_false_of_lt hi (Nat.lt_of_lt_of_le hb hpow)]
      simp [h32]

/-- The two fields of `kind | i << 16`, the argument of a table's lane at row `i`. -/
theorem table_arg {kind i : Nat} (hk : kind < 4) (hi : i < 2 ^ 31) :
    (BitVec.ofNat 64 kind ||| BitVec.ofNat 64 i <<< 16) &&& 0xFF#64 = BitVec.ofNat 64 kind ∧
    ((BitVec.ofNat 64 kind ||| BitVec.ofNat 64 i <<< 16) >>> 16) &&& 0xFFFFFFFF#64 = BitVec.ofNat 64 i := by
  have h := pack_kind_depth_base kind 0 i hk (by decide) hi
  dsimp only at h
  rw [show BitVec.ofNat 64 kind ||| BitVec.ofNat 64 0 <<< 8 = BitVec.ofNat 64 kind by simp] at h
  exact ⟨h.1, h.2.2⟩

theorem maskOf_eq_zero_iff (b : Bool) : maskOf b = 0#64 ↔ b = false := by
  cases b <;> simp [maskOf]

theorem maskOf_and_maskOf (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by
  cases a <;> cases b <;> decide

/-- Reads the guard and mux wires `sop_prune_wires` leaves as propositions about heap words, and
drops what the guards already decide. -/
macro "zl_words" : tactic => `(tactic|
  simp only [muxVal64, isZeroMask64, neZeroMask64, ltuMask64, maskOf_or_maskOf, maskOf_not_eq,
    maskOf_and_maskOf, maskOf_getLsbD_zero, maskOf_eq_zero_iff,
    BitVec.xor_eq_zero_iff, decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.not_eq_false', ne_eq] at *)

/-- Rewrites with the listed facts wherever they decide a guard. -/
syntax "zl_fire" "[" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| zl_fire [$hs,*] $[$l]?) => `(tactic|
      simp only [$hs,*, BitVec.reduceEq, ↓reduceIte, not_true_eq_false, not_false_eq_true, decide_true,
        decide_false, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true,
        Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        true_and, and_true, false_and, and_false,
        true_or, or_true, false_or, or_false, forall_const, false_implies, imp_false,
        true_implies, implies_true] $[$l]?)

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.bookSem_extract_spongeQueries
  PanZk.ZkLean.SemVmBookSound.merkleClimb_sound_on
  PanZk.ZkLean.SemVmBookSound.lvlHash_inj_on
  PanZk.ZkLean.SemVmBookSound.lvlListHash_inj_on
  PanZk.ZkLean.SemVmBookSound.exprHash_inj_on
  PanZk.ZkLean.SemVmBookSound.tooth_c07_odd_hashAlloc_addK_forges_merkle_root
