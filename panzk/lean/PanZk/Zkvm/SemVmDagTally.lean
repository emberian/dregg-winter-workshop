-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmRootBound
import PanZk.Zkvm.SemVmBookDigest
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmDagTally` — adding to one leaf of a committed tree, under the root-bound entry

The state is a binary tree of depth `n` whose leaves are blocks of eight words and whose inner nodes
are the digests of their two children (`Tree`, `root`). A call's one public word `arg1` names a leaf
by its low `n` bits, lowest first from the root, and adds the bits above them to the leaf's first
word modulo `2^64` (`tally`).

* **The book (`tallyBook n`).** `arg0` is the pointer of the root-bound entry
  (`SemVmRootBound.rootBoundEntryCircuit`): cells `arg0, arg0 ^ 1` hold `pre_root` and the first word
  of cell `arg0 + 2` points to the root node. A node at `p` is its block (cells `p, p ^ 1, p + 2,
  (p + 2) ^ 1`) and its children's pointers (cell `p + 4`). Region `1` receives a node's pointer, the
  remaining key, the remaining depth and the digest its parent holds for it; it hashes the block and
  traps when the digest differs, so the pointers are advice and the blocks are authenticated. It
  calls itself on one child, puts the child's new digest into the block, and returns a pointer to
  the new block's digest: two sponge instances per level.
* **Its program (`tallyP`) and contracts (`tallyBook_regions`).** The root region's run is one of
  `tallyP n` over the hash DAG under `pre_root`.
* **What a proof means (`tally_sound`).** If `pre_root` is the root of a tree `t`, the settled root
  of a completed run is the root of `tally t arg1`, or two blocks collide among those the trace
  hashed and those on the leaf's path. -/

namespace PanZk.Zkvm.SemVmDagTally

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState (hashRec)
open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.SemVmRootBound

set_option autoImplicit false

/-! ## 1. The state and its step -/

/-- A tree of depth `n`; a leaf is its block. -/
def Tree : Nat → Type
  | 0 => Block
  | n + 1 => Tree n × Tree n

/-- Every leaf is eight words. -/
def WellSized : (n : Nat) → Tree n → Prop
  | 0, b => List.length (α := BitVec 64) b = 8
  | n + 1, t => WellSized n t.1 ∧ WellSized n t.2

/-- A tree's commitment. -/
def root (H : Block → Dig) : (n : Nat) → Tree n → Dig
  | 0, b => H b
  | n + 1, t => H (root H n t.1 ++ root H n t.2)

/-- A leaf with `k` added to its first word. -/
def bump (b : Block) (k : BitVec 64) : Block := (b.getD 0 0#64 + k) :: b.drop 1

/-- **The step**: descend by the key's bits, add what remains of it at the leaf. -/
def tally : (n : Nat) → Tree n → BitVec 64 → Tree n
  | 0, b, k => bump b k
  | n + 1, t, k => if k.getLsbD 0 then (t.1, tally n t.2 (k >>> 1)) else (tally n t.1 (k >>> 1), t.2)

/-- The digest a node holds for the child the key selects. -/
def childOf (b : Block) (k : BitVec 64) : Dig := if k.getLsbD 0 then b.drop 4 else b.take 4

/-- A node with that digest replaced. -/
def putChild (b : Block) (k : BitVec 64) (d : Dig) : Block := if k.getLsbD 0 then b.take 4 ++ d else d ++ b.drop 4

/-- **The step on digests**: open the node, step the selected child, hash the new node. -/
def tallyP : Nat → Dig → BitVec 64 → DagProg Dig
  | 0, d, k => .opn d fun b => .mk (bump b k) .ret
  | n + 1, d, k => .opn d fun b => (tallyP n (childOf b k) (k >>> 1)).bind fun d' => .mk (putChild b k d') .ret

/-- The blocks on the selected leaf's path: each old node on the way down, each new one back up. -/
def pathBlocks (H : Block → Dig) : (n : Nat) → Tree n → BitVec 64 → List Block
  | 0, b, k => [b, bump b k]
  | n + 1, t, k =>
    (root H n t.1 ++ root H n t.2) :: ((if k.getLsbD 0 then pathBlocks H n t.2 (k >>> 1) else pathBlocks H n t.1 (k >>> 1)) ++
      [root H n (tally (n + 1) t k).1 ++ root H n (tally (n + 1) t k).2])

theorem root_length {H : Block → Dig} (hlen : ∀ b, b.length = 8 → (H b).length = 4) :
    ∀ (n : Nat) (t : Tree n), WellSized n t → (root H n t).length = 4
  | 0, _, h => hlen _ h
  | n + 1, t, h => hlen _ (by rw [List.length_append, root_length hlen n t.1 h.1, root_length hlen n t.2 h.2])

theorem bump_length {b : Block} (h : b.length = 8) (k : BitVec 64) : (bump b k).length = 8 := by
  simp [bump, h]

theorem tally_wellSized : ∀ (n : Nat) (t : Tree n) (k : BitVec 64), WellSized n t → WellSized n (tally n t k)
  | 0, _, k, h => bump_length h k
  | n + 1, t, k, h => by
    by_cases hk : k.getLsbD 0 = true
    · simp only [tally, hk, ↓reduceIte]
      exact ⟨h.1, tally_wellSized n t.2 _ h.2⟩
    · simp only [tally, hk, ↓reduceIte, Bool.false_eq_true]
      exact ⟨tally_wellSized n t.1 _ h.1, h.2⟩

/-- **On a committed tree the program computes the step**: from the root of `t` it ends in the root
of `tally t k`, hashing the blocks of the path. -/
theorem tree_runs {H : Block → Dig} (hlen : ∀ b, b.length = 8 → (H b).length = 4) :
    ∀ (n : Nat) (t : Tree n) (k : BitVec 64), WellSized n t →
      Runs (spongeOf H) (tallyP n (root H n t) k) (pathBlocks H n t k) (root H n (tally n t k))
  | 0, b, k, h => .opn h (hlen _ h) ⟨b, h, rfl⟩ (.mk (bump_length h k) (hlen _ (bump_length h k)) ⟨_, bump_length h k, rfl⟩ (.ret _))
  | n + 1, t, k, h => by
    have h1 := root_length hlen n t.1 h.1
    have h2 := root_length hlen n t.2 h.2
    have h8 : (root H n t.1 ++ root H n t.2).length = 8 := by rw [List.length_append, h1, h2]
    refine .opn h8 (hlen _ h8) ⟨_, h8, rfl⟩ ?_
    by_cases hk : k.getLsbD 0 = true
    · have h2' := root_length hlen n _ (tally_wellSized n t.2 (k >>> 1) h.2)
      have h8' : (root H n t.1 ++ root H n (tally n t.2 (k >>> 1))).length = 8 := by rw [List.length_append, h1, h2']
      have ih := tree_runs hlen n t.2 (k >>> 1) h.2
      simp only [childOf, putChild, tally, hk, ↓reduceIte, root, List.drop_left' h1, List.take_left' h1]
      exact ih.bind (.mk h8' (hlen _ h8') ⟨_, h8', rfl⟩ (.ret _))
    · have h1' := root_length hlen n _ (tally_wellSized n t.1 (k >>> 1) h.1)
      have h8' : (root H n (tally n t.1 (k >>> 1)) ++ root H n t.2).length = 8 := by rw [List.length_append, h1', h2]
      have ih := tree_runs hlen n t.1 (k >>> 1) h.1
      simp only [childOf, putChild, tally, hk, ↓reduceIte, root, List.drop_left' h1, List.take_left' h1, Bool.false_eq_true]
      exact ih.bind (.mk h8' (hlen _ h8') ⟨_, h8', rfl⟩ (.ret _))

/-! ## 2. The book -/

/-- One node. Carried: the remaining depth, then the digest the parent holds. -/
def visitProg : SemM (W .hashPtr) := do
  let p ← arg0W
  let key ← arg1W
  let depth ← carryInW 0
  let d0 ← carryInW 1
  let d1 ← carryInW 2
  let d2 ← carryInW 3
  let d3 ← carryInW 4
  let selfId ← constW 1#64
  let p2 ← addKW p 2#64
  let p4 ← addKW p 4#64
  let lo ← hashReadW ⟨p.id⟩
  let hi ← hashReadW ⟨p2.id⟩
  let (lp, rp) ← consReadW ⟨p4.id⟩
  let h ← hash8W lo.1 lo.2.1 lo.2.2.1 lo.2.2.2 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  requireEqW h.1 d0
  requireEqW h.2.1 d1
  requireEqW h.2.2.1 d2
  requireEqW h.2.2.2 d3
  let inner ← neZeroW depth
  let right ← bit0W key
  let c0 ← muxW right hi.1 lo.1
  let c1 ← muxW right hi.2.1 lo.2.1
  let c2 ← muxW right hi.2.2.1 lo.2.2.1
  let c3 ← muxW right hi.2.2.2 lo.2.2.2
  let cp ← muxW right rp lp
  let key' ← shrW key 1
  let depth' ← subKW depth 1#64
  let r ← withGuard inner (callW selfId cp key' [depth', c0, c1, c2, c3])
  let nd ← withGuard inner (hashReadW ⟨r.id⟩)
  let sum ← addW lo.1 key
  let onRight ← inner &&w right
  let notRight ← ~w right
  let onLeft ← inner &&w notRight
  let leaf0 ← muxW inner lo.1 sum
  let o0 ← muxW onLeft nd.1 leaf0
  let o1 ← muxW onLeft nd.2.1 lo.2.1
  let o2 ← muxW onLeft nd.2.2.1 lo.2.2.1
  let o3 ← muxW onLeft nd.2.2.2 lo.2.2.2
  let o4 ← muxW onRight nd.1 hi.1
  let o5 ← muxW onRight nd.2.1 hi.2.1
  let o6 ← muxW onRight nd.2.2.1 hi.2.2.1
  let o7 ← muxW onRight nd.2.2.2 hi.2.2.2
  let o ← hash8W o0 o1 o2 o3 o4 o5 o6 o7
  hashAllocW o.1 o.2.1 o.2.2.1 o.2.2.2

/-- The root region: the root record's digest, the root node's pointer, the visit. -/
def startProg (n : Nat) : SemM (W .u64) := do
  let p ← arg0W
  let key ← arg1W
  let visitId ← constW 1#64
  let depth ← constW (BitVec.ofNat 64 n)
  let d ← hashReadW ⟨p.id⟩
  let p2 ← addKW p 2#64
  let (node, _) ← consReadW ⟨p2.id⟩
  callW visitId node key [depth, d.1, d.2.1, d.2.2.1, d.2.2.2]

def startSrc (n : Nat) : SemSrc := SemM.region 0 "dag_tally_start" 1 (startProg n)
def visitSrc : SemSrc := SemM.regionC 1 "dag_tally_visit" 1 5 visitProg

def tallyBook (n : Nat) : SemBook :=
  { name := s!"dag_tally_{n}", hashKind := .turboShake12, rootMode := .arenaHashPtr, srcs := [startSrc n, visitSrc] }

/-! ## 3. Its contracts -/

/-- Region `1`: a run of `tallyP` at the carried depth from the carried digest. -/
def tallyContracts (n : Nat) (sponge : SpongeRel) : BookContracts (tallyBook n)
  | 0, mem, a0, a1, _, ret => RunsDag sponge (tallyP n) mem a0 a1 ret
  | 1, mem, _, key, depth :: d, ret => ∃ Q, Runs sponge (tallyP depth.toNat d key) Q (hashRec mem ret)
  | _, _, _, _, _, _ => True

theorem start_region (n : Nat) (hn : n < 2 ^ 64) (sponge : SpongeRel) :
    RegionSatisfiesContract (tallyBook n) sponge (tallyContracts n sponge) (startSrc n) := by
  apply regionSatisfiesContract_of_bwp0
  intro mem a0 a1 V es₁ h0 h1
  dsimp only [startProg]
  sem_bvcgen
  simp_all only [ContractCallOk, tallyContracts, List.map_cons, List.map_nil, true_implies, RunsDag, hashRec,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, show 1 % 2 ^ 64 = 1 by decide]

/-- The visit's own reasoning: from the opened node, the child's run and the rehashed node to a run
of `tallyP` at this node. -/
theorem visit_combine {sponge : SpongeRel} {mem : Heap}
    {dep key l0 l1 l2 l3 h0 h1 h2 h3 d0 d1 d2 d3 r n0 n1 n2 n3 o0 o1 o2 o3 ret : BitVec 64}
    (hin : sponge ([l0, l1, l2, l3, h0, h1, h2, h3] ++ [d0, d1, d2, d3]))
    (hcall : dep ≠ 0#64 → ∃ Q, Runs sponge (tallyP (dep - 1#64).toNat
      [if key.getLsbD 0 = true then h0 else l0, if key.getLsbD 0 = true then h1 else l1,
       if key.getLsbD 0 = true then h2 else l2, if key.getLsbD 0 = true then h3 else l3] (key >>> 1)) Q (hashRec mem r))
    (hnd : dep ≠ 0#64 → n0 = (mem r).1 ∧ n1 = (mem r).2 ∧ n2 = (mem (r ^^^ 1#64)).1 ∧ n3 = (mem (r ^^^ 1#64)).2)
    (hout : sponge ([if dep ≠ 0#64 ∧ key.getLsbD 0 = false then n0 else if dep ≠ 0#64 then l0 else l0 + key,
       if dep ≠ 0#64 ∧ key.getLsbD 0 = false then n1 else l1, if dep ≠ 0#64 ∧ key.getLsbD 0 = false then n2 else l2,
       if dep ≠ 0#64 ∧ key.getLsbD 0 = false then n3 else l3, if dep ≠ 0#64 ∧ key.getLsbD 0 = true then n0 else h0,
       if dep ≠ 0#64 ∧ key.getLsbD 0 = true then n1 else h1, if dep ≠ 0#64 ∧ key.getLsbD 0 = true then n2 else h2,
       if dep ≠ 0#64 ∧ key.getLsbD 0 = true then n3 else h3] ++ [o0, o1, o2, o3]))
    (hret : mem ret = (o0, o1) ∧ mem (ret ^^^ 1#64) = (o2, o3)) :
    ∃ Q, Runs sponge (tallyP dep.toNat [d0, d1, d2, d3] key) Q (hashRec mem ret) := by
  have hrec : hashRec mem ret = [o0, o1, o2, o3] := by simp only [hashRec, hret.1, hret.2]
  rw [hrec]
  by_cases hz : dep = 0#64
  · subst hz
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hout
    exact ⟨_, .opn rfl rfl hin (.mk rfl rfl hout (.ret _))⟩
  · obtain ⟨Q, hQ⟩ := hcall hz
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hnd hz
    have hd0 : dep.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
    have hd1 : dep.toNat = (dep - 1#64).toNat + 1 := by
      have := dep.isLt
      rw [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 by decide]
      omega
    rw [hd1]
    by_cases hk : key.getLsbD 0 = true
    · simp only [hz, hk, ne_eq, not_false_eq_true, true_and, ↓reduceIte, Bool.true_eq_false] at hout hQ
      refine ⟨_ :: (Q ++ [_]), .opn rfl rfl hin (Runs.bind (a := hashRec mem r) ?_ (.mk ?_ rfl ?_ (.ret _)))⟩
      · simpa only [childOf, hk, ↓reduceIte, List.drop_succ_cons, List.drop_zero] using hQ
      · unfold putChild
        split <;> rfl
      · simpa only [putChild, hk, ↓reduceIte, hashRec, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append] using hout
    · simp only [Bool.not_eq_true] at hk
      simp only [hz, hk, ne_eq, not_false_eq_true, true_and, ↓reduceIte, Bool.false_eq_true] at hout hQ
      refine ⟨_ :: (Q ++ [_]), .opn rfl rfl hin (Runs.bind (a := hashRec mem r) ?_ (.mk ?_ rfl ?_ (.ret _)))⟩
      · simpa only [childOf, hk, ↓reduceIte, Bool.false_eq_true, List.take_succ_cons, List.take_zero] using hQ
      · unfold putChild
        split <;> rfl
      · simpa only [putChild, hk, ↓reduceIte, Bool.false_eq_true, hashRec, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append] using hout

set_option maxHeartbeats 2000000 in
theorem visit_region (n : Nat) (sponge : SpongeRel) :
    RegionSatisfiesContract (tallyBook n) sponge (tallyContracts n sponge) visitSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem p key cs hcs V es₁ h0 h1 hvc
  obtain ⟨depth, d0, d1, d2, d3, rfl⟩ : ∃ depth d0 d1 d2 d3, cs = [depth, d0, d1, d2, d3] := by
    match cs, hcs with
    | [a, b, c, d, e], _ => exact ⟨_, _, _, _, _, rfl⟩
  have hv0 : V (2 + 0) = depth := hvc 0 (by decide)
  have hv1 : V (2 + 1) = d0 := hvc 1 (by decide)
  have hv2 : V (2 + 2) = d1 := hvc 2 (by decide)
  have hv3 : V (2 + 3) = d2 := hvc 3 (by decide)
  have hv4 : V (2 + 4) = d3 := hvc 4 (by decide)
  clear hvc hcs
  dsimp only [visitProg]
  sem_bvcgen
  rename_i hout _ _ _ _ hret _
  change ∃ Q, Runs sponge (tallyP depth.toNat [d0, d1, d2, d3] key) Q (hashRec mem _)
  simp only [show (0 < 64) = True by decide, true_and, Bool.not_eq_true'] at hout
  refine visit_combine (by assumption) ?_ (by assumption) hout hret
  intro hz
  have hcall := (by assumption : _ → ContractCallOk (tallyContracts n sponge) mem _) hz rfl
  simp only [List.map_cons, List.map_nil, *] at hcall
  exact hcall

/-- Every region of the book meets its contract. -/
theorem tallyBook_regions (n : Nat) (hn : n < 2 ^ 64) (sponge : SpongeRel) :
    ∀ src ∈ (tallyBook n).srcs, RegionSatisfiesContract (tallyBook n) sponge (tallyContracts n sponge) src := by
  intro src hsrc
  simp only [tallyBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
  rcases hsrc with rfl | rfl
  · exact start_region n hn sponge
  · exact visit_region n sponge

/-! ## 4. What a proof means -/

/-- **On a committed tree the settled root is the step's**, or two blocks collide among those the
trace hashed and those of the path. -/
theorem transition_on_tree {sponge : SpongeRel} {H : Block → Dig} (hH : SpongeFn sponge H)
    (hlen : ∀ b, b.length = 8 → (H b).length = 4) {n : Nat} {t : Tree n} (ht : WellSized n t)
    {arg : BitVec 64} {Q : List Block} {post : Dig} (h : Runs sponge (tallyP n (root H n t) arg) Q post) :
    post = root H n (tally n t arg) ∨ Broken H (Q ++ pathBlocks H n t arg) :=
  (runs_agree hH (spongeOf_fn H) h (tree_runs hlen n t arg ht)).imp And.left id

/-- Two different blocks have one digest, each of them a block that `sponge` was asked, or one of `R`. -/
def AskedAlike (sponge : SpongeRel) (H : Block → Dig) (R : List Block) : Prop :=
  ∃ x y : Block, (sponge (x ++ H x) ∨ x ∈ R) ∧ (sponge (y ++ H y) ∨ y ∈ R) ∧ x.length = 8 ∧ y.length = 8 ∧ x ≠ y ∧ H x = H y

theorem AskedAlike.of_broken {sponge : SpongeRel} {H : Block → Dig} {Q R : List Block} (asked : ∀ b ∈ Q, sponge (b ++ H b))
    (h : Broken H (Q ++ R)) : AskedAlike sponge H R :=
  let ⟨x, hx, y, hy, r⟩ := h
  ⟨x, y, (List.mem_append.1 hx).imp_left (asked x), (List.mem_append.1 hy).imp_left (asked y), r⟩

/-- The depth of the emitted book. -/
def depth : Nat := 16

theorem tallyBook_anchors_ok : checkBookAnchors (tallyBook depth) 0 = true := by decide +kernel

/-- Specialize the verified region contracts to the root record. The
recursive visit, including its returned hash pointer, is justified by
the call derivation in the book. -/
theorem tally_run {mem : Heap} {sponge : SpongeRel} {r : SRec}
    (h : BookSem (tallyBook depth) mem sponge r) (entry : r.region = 0#64) (ok : r.status = 0#64) :
    RunsDag sponge (tallyP depth) mem r.arg0 r.arg1 r.ret :=
  prove_sembook_sound (tallyBook depth) 0 tallyBook_anchors_ok sponge (tallyContracts depth sponge)
    (tallyBook_regions depth (by decide) sponge) mem r h entry ok

/-- At the book boundary the two pointers name a transition of the
tally program, with the blocks queried in this very execution. -/
theorem tally_record_transition {mem : Heap} {sponge : SpongeRel} {r : SRec}
    {H : Block → Dig} (hH : SpongeFn sponge H) (hlen : ∀ b, b.length = 8 → (H b).length = 4)
    (h : BookSem (tallyBook depth) mem sponge r) (entry : r.region = 0#64) (ok : r.status = 0#64) :
    RootTransition sponge H (tallyP depth) (hashRec mem r.arg0) r.arg1 (hashRec mem r.ret) := by
  obtain ⟨_, run⟩ := tally_run h entry ok
  exact runsDag_transition hH hlen run

/-- **An accepted proof of the emitted book.** From the links and rows of a trace under the
root-bound entry (`SemVmRootBound.root_bound_trace_sound`'s hypotheses): on status `0` the settled
root is a `RootTransition` of `tallyP` from `pre_root`, and for every tree `t` that `pre_root`
commits the settled root is the root of `tally t arg1`, or two blocks among those of the trace's own
sponge tables and the path's collide under the Keccak-p sponge; on any other status it is `pre_root`. -/
theorem tally_sound (T : Trace) (rounds : Nat) (dom : UInt8)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ (tallyBook depth).srcs ∧ (SemReg.compile l.1).circuit.Sat l.2 ∧
      (SemReg.compile l.1).FieldSat l.2)
    (hEntrySat : (rootBoundEntryCircuit T.obl).Sat T.entry)
    (hOk : RootBoundLinksOk T (tallyBook depth))
    (hReal : ∀ io, T.spongeRel io → SpongeReal rounds dom io ∨ PermReal rounds io)
    (hwe : T.entry entryWEn = BitVec.allOnes 64) (hcopy : T.RootCopy entryRecord)
    (hReg : T.entry entryWRegion = 0#64) :
    (T.entry entryWStatus = 0#64 →
      RootTransition T.spongeRel (spongeOutOf rounds dom) (tallyP depth) (entryPreRoots.map T.entry)
        (T.entry entryWArg1) (entrySettledRoots.map T.entry) ∧
      ∀ t : Tree depth, WellSized depth t → root (spongeOutOf rounds dom) depth t = entryPreRoots.map T.entry →
        entrySettledRoots.map T.entry = root (spongeOutOf rounds dom) depth (tally depth t (T.entry entryWArg1)) ∨
          AskedAlike T.spongeRel (spongeOutOf rounds dom) (pathBlocks (spongeOutOf rounds dom) depth t (T.entry entryWArg1))) ∧
    (T.entry entryWStatus ≠ 0#64 → entrySettledRoots.map T.entry = entryPreRoots.map T.entry) := by
  have h := root_bound_trace_sound (tallyBook depth) 0 T tallyBook_anchors_ok rounds dom (tallyP depth)
    (tallyContracts depth T.spongeRel) (tallyBook_regions depth (by decide) T.spongeRel)
    (fun _ _ _ _ hc => hc) hSat hEntrySat hOk hReal hwe hcopy hReg
  have hlen : ∀ b : Block, b.length = 8 → (spongeOutOf rounds dom b).length = 4 := fun b _ => by simp [spongeOutOf]
  refine ⟨fun hz => ⟨h.1 hz, fun t ht hroot => ?_⟩, h.2⟩
  obtain ⟨Q, hQ, hex, _⟩ := h.1 hz
  have asked : ∀ b ∈ Q, T.spongeRel (b ++ spongeOutOf rounds dom b) := fun b hb => (hQ b hb).2
  rcases hex with hex | hc
  · rw [← hroot] at hex
    have hr := evalDag_runs hlen (storeOf_linked _ Q) _ _ _ hex
    exact (transition_on_tree (spongeOf_fn _) hlen ht hr).imp_right (.of_broken asked)
  · exact Or.inr (.of_broken asked (hc.mono fun b hb => List.mem_append_left _ hb))

theorem tally_linksWF : LinksWF (tallyBook depth) := by kernel_decide

/-- The tally conclusion from the entry-specific link checks, outside
their small-pass alternative. No link facts are supplied by the caller. -/
theorem tally_of_checks {R : Type} [Dsig.Piop.LawfulIntegralDomain R] [DecidableEq R]
    (S : List R) (hS : S.Nodup) (T : Trace) (rounds : Nat) (dom : UInt8)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ (tallyBook depth).srcs ∧ (SemReg.compile l.1).circuit.Sat l.2 ∧
      (SemReg.compile l.1).FieldSat l.2)
    (hEntrySat : (rootBoundEntryCircuit T.obl).Sat T.entry)
    (good : ¬ ∃ c ∈ (regionTrace T).checksWithArena (R := R) (tallyBook depth) (rootBoundArenaLink T), c.Small S)
    (hReal : ∀ io, T.spongeRel io → SpongeReal rounds dom io ∨ PermReal rounds io)
    (hwe : T.entry entryWEn = BitVec.allOnes 64) (hcopy : T.RootCopy entryRecord)
    (hReg : T.entry entryWRegion = 0#64) :
    (T.entry entryWStatus = 0#64 →
      RootTransition T.spongeRel (spongeOutOf rounds dom) (tallyP depth) (entryPreRoots.map T.entry)
        (T.entry entryWArg1) (entrySettledRoots.map T.entry) ∧
      ∀ t : Tree depth, WellSized depth t → root (spongeOutOf rounds dom) depth t = entryPreRoots.map T.entry →
        entrySettledRoots.map T.entry = root (spongeOutOf rounds dom) depth (tally depth t (T.entry entryWArg1)) ∨
          AskedAlike T.spongeRel (spongeOutOf rounds dom) (pathBlocks (spongeOutOf rounds dom) depth t (T.entry entryWArg1))) ∧
    (T.entry entryWStatus ≠ 0#64 → entrySettledRoots.map T.entry = entryPreRoots.map T.entry) :=
  tally_sound T rounds dom hSat hEntrySat
    (rootBoundLinks_of_checks S hS T _ tally_linksWF (fun l hl => (hSat l hl).1) good) hReal hwe hcopy hReg

/-- The `SVR1` bytes Rust loads. -/
def tallyRootBook : ByteArray := encodeRootBoundBook (tallyBook depth)

/-- The digest that names the book in a statement. -/
def tallyDigest : List UInt8 :=
  Dsig.Emit.turboShake256List tallyRootBook.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

#assert_std_axioms tally_record_transition tally_of_checks

end PanZk.Zkvm.SemVmDagTally

#assert_std_axioms
  PanZk.Zkvm.SemVmDagTally.tree_runs
  PanZk.Zkvm.SemVmDagTally.tallyBook_regions
  PanZk.Zkvm.SemVmDagTally.tally_sound
