import Dsig.Logic.SimplicialNerveCocycle
import Dsig.Logic.ParitySinglePerm
import Dsig.Logic.OpenFixDoubleCat
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Logic.IncrementalAndModularParity` — Incremental Cartesian-Bracket Maintenance & Compositional `OpenFix` Chain Solving

Exploits the simplicial-nerve Cartesian spine (`SimplicialNerveCocycle`, `ParitySinglePerm`)
and the `OpenFix` double category (`OpenFixDoubleCat`) to mechanize two algorithmic pillars:

## Part 1: Incremental Parity Maintenance (`updateParityIncrementalOn`, `IndexedParityCert`)
1. **`O(|ΔE|)` Fast-Path Admissibility (`fastAcceptAddedEdges_sound`, `fastAccept_steps_le`)**:
   Given an accepted `SinglePermCert` `C` for `G` with canonical left bounds `L = bounds G C`,
   inserting edge batch `ΔE` requires **zero re-solving** whenever every `(u, v) ∈ ΔE` either
   originates at a winner-owned vertex (`G.own u = C.w u`, where `C.choice[u]` stays valid)
   or originates at a loser-owned vertex and respects `Legal G C L u v`. The fast-path check
   count is `≤ 6 * ΔE.length` elementary checks — completely independent of `n`, `m`, and `d`.
2. **Minimal Closed Cartesian-Spine Bracket Splicing (`expandBracket_spec`,
   `spliceIntervalCertifying_extension_sound`, `updateParityIncrementalOn_complete`)**:
   When a batch of failing edges stays inside one winning region `p`, `expandBracket` computes
   the unique minimal closed rank bracket `[a, b]` around the failing endpoints in `O(b - a)`
   steps. Because `ClosedBracket` forbids interior barriers from `> b` (`no_interior_barrier`)
   and left exits below `a` (`no_left_exit`), re-solving only the `(b - a + 2)`-vertex induced
   sub-game (with one win-sink for forward escapes `> b`) and patching only the `b - a + 1`
   entries inside `[a, b]` yields an accepted `SinglePermCert` for any updated graph `G'`
   satisfying `AddedEdgesSpec G ΔE G'` whenever no vertex in `[a, b]` flips winner; otherwise
   `updateParityIncrementalOn` falls back to `solveParityCertifying G'`.
   `IndexedParityCert G` bundles `(cert, inv, prios, leftBounds)` with canonical equality proofs
   so callers cannot accidentally supply mismatched auxiliary arrays.

## Part 2: Compositional Two-Sided `OpenFix` Summarization & Tail-Recursive `O(n)` Chain Pasting
1. **Two-Sided Exact Certifying Open-Module Solver (`solveOpenModule`, `BothSidedOpenCert`)**:
   Solves any `M : OpenParitySys I O` for any exit winning mask `maskOut : BitVec O.n`,
   returning a kernel-verified `ModuleSummary M` carrying BOTH an Even dominion certificate
   (`OpenParityCert` on `W = true`) AND a dual Odd dominion certificate (`OddOpenParityCert`
   on `W = false`, bridged to `OpenFixDoubleCat` via `dualOpenSys`). Two-sided certification
   rules out trivial under-approximating stubs (`stub_W_false_rejected_by_oddCert`).
2. **Memoized Backward-Interface Chain Solver (`solveModularChainCertifying`)**:
   Given a feed-forward template library `lib : Array (OpenParitySys I I)`, a stage sequence
   `stages : List (Fin lib.size)`, and a terminal module `B : OpenParitySys I O`, solves each
   `(templateId, outputMask)` pair at most once (`modularChain_memo_bound`: template solves
   `≤ lib.size * 2 ^ I.n` plus `1` terminal solve of `B`, with `O(1)` hit lookup in a flat
   `lib.size * 2 ^ I.n` table), pastes BOTH Even and Odd certificates across every interface
   (`modularChain_cert_valid`), caches a flat rank array once per solved template
   (`CachedTemplateSummary`), and materializes the global rank array in one tail-recursive
   `O(n)` array-lookup sweep (`modularChain_pasting_linear`, `materializeChainRanks_eq_certRank`).
-/

namespace Dsig.Logic.IncrementalAndModularParity
open Dsig.Logic.SimplicialNerveCocycle Dsig.Logic.ParitySinglePerm
open Dsig.Logic.OpenFixDoubleCat
set_option autoImplicit false

/-! ## Part 1: Incremental Parity Maintenance -/

/-! ### 1.1 Edge Insertion (`addEdges`) and `O(|ΔE|)` Fast-Path Acceptance -/

/-- Insert a batch of directed edges `ΔE` into a CSR `ParityGame`, preserving vertex count,
owners, priorities, and all existing edges (dropping out-of-range endpoints). -/
def addEdges (G : ParityGame) (ΔE : List (Nat × Nat)) : ParityGame :=
  Evaluation.csr <| (List.range G.numVerts).map fun v =>
    let added := (ΔE.filter fun e => e.1 == v).map Prod.snd
    { player := G.own v, prio := G.pr v, dst := G.adj v ++ added }

theorem addEdges_wf (G : ParityGame) (ΔE : List (Nat × Nat)) : (addEdges G ΔE).WF :=
  Evaluation.csr_wf _

theorem addEdges_numVerts (G : ParityGame) (ΔE : List (Nat × Nat)) :
    (addEdges G ΔE).numVerts = G.numVerts := by
  simp [addEdges, Evaluation.csr_numVerts]

theorem addEdges_own (G : ParityGame) (ΔE : List (Nat × Nat)) {v : Nat} (hv : v < G.numVerts) :
    (addEdges G ΔE).own v = G.own v := by
  have hlen : v < ((List.range G.numVerts).map fun u =>
      ({ player := G.own u, prio := G.pr u,
         dst := G.adj u ++ (ΔE.filter fun e => e.1 == u).map Prod.snd } : Evaluation.Row)).length := by
    simpa using hv
  simpa [addEdges] using Evaluation.csr_own _ hlen

theorem addEdges_pr (G : ParityGame) (ΔE : List (Nat × Nat)) {v : Nat} (hv : v < G.numVerts) :
    (addEdges G ΔE).pr v = G.pr v := by
  have hlen : v < ((List.range G.numVerts).map fun u =>
      ({ player := G.own u, prio := G.pr u,
         dst := G.adj u ++ (ΔE.filter fun e => e.1 == u).map Prod.snd } : Evaluation.Row)).length := by
    simpa using hv
  simpa [addEdges] using Evaluation.csr_pr _ hlen

theorem addEdges_adj_iff (G : ParityGame) (ΔE : List (Nat × Nat)) {v : Nat}
    (hv : v < G.numVerts) (w : Nat) :
    w ∈ (addEdges G ΔE).adj v ↔ w < G.numVerts ∧ (w ∈ G.adj v ∨ (v, w) ∈ ΔE) := by
  have hlen : v < ((List.range G.numVerts).map fun u =>
      ({ player := G.own u, prio := G.pr u,
         dst := G.adj u ++ (ΔE.filter fun e => e.1 == u).map Prod.snd } : Evaluation.Row)).length := by
    simpa using hv
  have hadj := Evaluation.csr_adj _ hlen
  change (addEdges G ΔE).adj v = _ at hadj
  rw [hadj]
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range,
    List.mem_filter, decide_eq_true_eq, List.mem_append, List.mem_map, beq_iff_eq]
  constructor
  · rintro ⟨hmem, hlt⟩
    refine ⟨hlt, ?_⟩
    rcases hmem with h1 | ⟨⟨a, b⟩, ⟨hm, ha⟩, rfl⟩
    · exact Or.inl h1
    · subst ha; exact Or.inr hm
  · rintro ⟨hlt, hdisj⟩
    refine ⟨?_, hlt⟩
    rcases hdisj with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨(v, w), ⟨h2, rfl⟩, rfl⟩

/-- Abstract specification that `G'` is the result of inserting edge batch `ΔE` into `G`
(preserving vertex count, owners, priorities, and existing edges while dropping out-of-range
endpoints). Any `O(n + m + |ΔE|)` CSR builder or in-place graph updater satisfying this spec
can invoke `updateParityIncrementalOn` directly with zero `addEdges` rebuild overhead. -/
structure AddedEdgesSpec (G : ParityGame) (ΔE : List (Nat × Nat)) (G' : ParityGame) : Prop where
  wf : G'.WF
  numVerts : G'.numVerts = G.numVerts
  own : ∀ {v}, v < G.numVerts → G'.own v = G.own v
  pr : ∀ {v}, v < G.numVerts → G'.pr v = G.pr v
  adj_iff : ∀ {v}, v < G.numVerts → ∀ w,
    w ∈ G'.adj v ↔ w < G.numVerts ∧ (w ∈ G.adj v ∨ (v, w) ∈ ΔE)

theorem addEdges_spec (G : ParityGame) (ΔE : List (Nat × Nat)) :
    AddedEdgesSpec G ΔE (addEdges G ΔE) where
  wf := addEdges_wf G ΔE
  numVerts := addEdges_numVerts G ΔE
  own hv := addEdges_own G ΔE hv
  pr hv := addEdges_pr G ΔE hv
  adj_iff hv w := addEdges_adj_iff G ΔE hv w

/-- `O(1)` per-edge fast-path admissibility test: out-of-range edges (ignored by `addEdges`)
and edges out of winner-owned vertices pass immediately; edges out of loser-owned vertices
must satisfy `Legal G C L u v`. -/
def fastAcceptEdge (G : ParityGame) (C : SinglePermCert) (L : Array Nat) (e : Nat × Nat) : Bool :=
  let u := e.1
  let v := e.2
  if u < G.numVerts && v < G.numVerts then
    if G.own u == C.w u then true
    else decide (Legal G C L u v)
  else true

/-- Counted `O(|ΔE|)` fast-path verifier over an edge batch `ΔE`. -/
def fastAcceptAddedEdgesCounted (G : ParityGame) (C : SinglePermCert) (L : Array Nat) :
    List (Nat × Nat) → Bool × Nat
  | [] => (true, 0)
  | e :: es =>
    let u := e.1
    let v := e.2
    let (okE, costE) :=
      if u < G.numVerts && v < G.numVerts then
        if G.own u == C.w u then (true, 2)
        else (decide (Legal G C L u v), 6)
      else (true, 2)
    if okE then
      let (okRest, costRest) := fastAcceptAddedEdgesCounted G C L es
      (okRest, costE + costRest)
    else (false, costE)

/-- `O(|ΔE|)` fast-path batch verifier. -/
def fastAcceptAddedEdges (G : ParityGame) (C : SinglePermCert) (L : Array Nat)
    (ΔE : List (Nat × Nat)) : Bool :=
  (fastAcceptAddedEdgesCounted G C L ΔE).1

theorem fastAccept_steps_le (G : ParityGame) (C : SinglePermCert) (L : Array Nat)
    (ΔE : List (Nat × Nat)) :
    (fastAcceptAddedEdgesCounted G C L ΔE).2 ≤ 6 * ΔE.length := by
  induction ΔE with
  | nil => simp [fastAcceptAddedEdgesCounted]
  | cons e es ih =>
    unfold fastAcceptAddedEdgesCounted
    dsimp only
    split <;> rename_i h1
    · split <;> rename_i h2
      · simp only [↓reduceIte, List.length_cons]; omega
      · by_cases hok : decide (Legal G C L e.1 e.2) = true
        · simp only [hok, ↓reduceIte, List.length_cons]; omega
        · simp only [hok, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · simp only [↓reduceIte, List.length_cons]; omega

theorem fastAcceptAddedEdges_iff (G : ParityGame) (C : SinglePermCert) (L : Array Nat)
    (ΔE : List (Nat × Nat)) :
    fastAcceptAddedEdges G C L ΔE = true ↔ ∀ e ∈ ΔE, fastAcceptEdge G C L e = true := by
  induction ΔE with
  | nil => simp [fastAcceptAddedEdges, fastAcceptAddedEdgesCounted]
  | cons e es ih =>
    have hstep : (if e.1 < G.numVerts && e.2 < G.numVerts then
        if G.own e.1 == C.w e.1 then (true, 2) else (decide (Legal G C L e.1 e.2), 6)
      else (true, 2)).1 = fastAcceptEdge G C L e := by
      unfold fastAcceptEdge
      dsimp only
      split
      · split <;> rfl
      · rfl
    unfold fastAcceptAddedEdges fastAcceptAddedEdgesCounted
    dsimp only
    rw [hstep]
    by_cases hfe : fastAcceptEdge G C L e = true
    · simp only [hfe, ↓reduceIte]
      change fastAcceptAddedEdges G C L es = true ↔ _
      rw [ih]
      exact ⟨fun h x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hfe
        · exact h x hx',
        fun h x hx => h x (List.mem_cons_of_mem e hx)⟩
    · simp only [hfe, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hall
      exact hfe (hall e List.mem_cons_self)

private theorem inverse_in_bounds {G : ParityGame} {C : SinglePermCert}
    (hvalid : checkParitySinglePerm G C = true) {r : Nat} (hr : r < G.numVerts) :
    val (inverse G C) r < G.numVerts ∧ C.r (val (inverse G C) r) = r := by
  have hloc := (check_iff.mp hvalid).2.2
  have hperm := ranks_perm (fun v hv => (hloc v hv).1) (fun _ hi _ hj => rank_injective hvalid hi hj)
  have hmem : r ∈ G.verts.map C.r := hperm.mem_iff.mpr (List.mem_range.mpr hr)
  obtain ⟨v, hv, hrv⟩ := List.mem_map.mp hmem
  have hvlt : v < G.numVerts := List.mem_range.mp hv
  have hinv := (hloc v hvlt).2.1
  rw [hrv] at hinv
  exact ⟨hinv ▸ hvlt, hinv ▸ hrv⟩

private theorem same_meta_structures {G G' : ParityGame} {C : SinglePermCert}
    (hvalid : checkParitySinglePerm G C = true)
    (hn : G'.numVerts = G.numVerts)
    (hpr : ∀ v, v < G.numVerts → G'.pr v = G.pr v) :
    inverse G' C = inverse G C ∧
    priorities G' C = priorities G C ∧
    bounds G' C = bounds G C ∧
    evenCount G' C = evenCount G C := by
  have hinv : inverse G' C = inverse G C := by simp [inverse, hn]
  have hprio : priorities G' C = priorities G C := by
    unfold priorities
    rw [hinv]
    apply Array.ext (by simp [hn])
    intro i hi₁ hi₂
    have hi : i < G.numVerts := by simpa [hn] using hi₁
    simp only [Array.getElem_ofFn]
    exact hpr _ (inverse_in_bounds hvalid hi).1
  have hbd : bounds G' C = bounds G C := by simp [bounds, hprio]
  have hev : evenCount G' C = evenCount G C := by simp [evenCount, ParityGame.verts, hn]
  exact ⟨hinv, hprio, hbd, hev⟩

/-- General sound fast-path theorem for ANY well-formed edge extension `G'` of `G`. -/
theorem fastAccept_extension_sound (G G' : ParityGame) (C : SinglePermCert)
    (ΔE : List (Nat × Nat))
    (hvalid : checkParitySinglePerm G C = true)
    (hwf' : G'.WF)
    (hn : G'.numVerts = G.numVerts)
    (hown : ∀ v, v < G.numVerts → G'.own v = G.own v)
    (hpr : ∀ v, v < G.numVerts → G'.pr v = G.pr v)
    (hsub : ∀ v, v < G.numVerts → ∀ w ∈ G.adj v, w ∈ G'.adj v)
    (hnew : ∀ v, v < G.numVerts → ∀ w ∈ G'.adj v, w ∈ G.adj v ∨ (v, w) ∈ ΔE)
    (hfast : fastAcceptAddedEdges G C (bounds G C) ΔE = true) :
    checkParitySinglePerm G' C = true := by
  obtain ⟨hwf, hsz, hloc⟩ := check_iff.mp hvalid
  obtain ⟨hinv, _, hbd, hev⟩ := same_meta_structures hvalid hn hpr
  have hall := (fastAcceptAddedEdges_iff G C (bounds G C) ΔE).mp hfast
  refine check_iff.mpr ⟨hwf', ?_, ?_⟩
  · simpa [Sized, hn] using hsz
  · intro v hv'
    have hv : v < G.numVerts := hn ▸ hv'
    obtain ⟨hr, hi, hw, hmv, hedge⟩ := hloc v hv
    rw [hinv, hbd, hev]
    refine ⟨hn.symm ▸ hr, hi, hw, hn.symm ▸ hmv, ?_⟩
    rw [hown v hv]
    split at hedge <;> rename_i ho
    · rw [ite_eq_left ho]
      refine ⟨hsub v hv _ hedge.1, ?_⟩
      simpa [Legal, hpr v hv] using hedge.2
    · rw [ite_eq_right ho]
      intro w hw'
      rcases hnew v hv w hw' with hold | hadd
      · simpa [Legal, hpr v hv] using hedge w hold
      · have hwlt : w < G.numVerts := hn ▸ ParityGame.closed hwf' hv' hw'
        have hfe := hall (v, w) hadd
        unfold fastAcceptEdge at hfe
        have hltb : (v < G.numVerts && w < G.numVerts) = true := by simp [hv, hwlt]
        have hob : (G.own v == C.w v) = false := beq_false_of_ne ho
        simp only [hltb, ↓reduceIte, hob, Bool.false_eq_true, decide_eq_true_eq] at hfe
        simpa [Legal, hpr v hv] using hfe

/-- **`O(|ΔE|)` Fast-Path Theorem (`fastAcceptAddedEdges_sound`)**:
If `C` is valid for `G` and `fastAcceptAddedEdges G C (bounds G C) ΔE = true`, then `C` is
immediately a valid `SinglePermCert` for `addEdges G ΔE` with ZERO re-solving. -/
theorem fastAcceptAddedEdges_sound (G : ParityGame) (C : SinglePermCert)
    (ΔE : List (Nat × Nat))
    (hvalid : checkParitySinglePerm G C = true)
    (hfast : fastAcceptAddedEdges G C (bounds G C) ΔE = true) :
    checkParitySinglePerm (addEdges G ΔE) C = true := by
  have hwf := (check_iff.mp hvalid).1
  exact fastAccept_extension_sound G (addEdges G ΔE) C ΔE hvalid
    (addEdges_wf G ΔE) (addEdges_numVerts G ΔE)
    (fun _ hv => addEdges_own G ΔE hv)
    (fun _ hv => addEdges_pr G ΔE hv)
    (fun v hv w hw => (addEdges_adj_iff G ΔE hv w).mpr ⟨ParityGame.closed hwf hv hw, Or.inl hw⟩)
    (fun v hv w hw => ((addEdges_adj_iff G ΔE hv w).mp hw).2)
    hfast

/-! ### 1.2 Minimal Closed Cartesian-Spine Brackets (`ClosedBracket` & `expandBracket`) -/

/-- Lower rank endpoint of winning region `p` (`0` for Even, `evenCount` for Odd). -/
def regionLo (G : ParityGame) (C : SinglePermCert) (p : Bool) : Nat :=
  if p then evenCount G C else 0

/-- Exclusive upper rank endpoint of winning region `p` (`evenCount` for Even, `numVerts` for Odd). -/
def regionHi (G : ParityGame) (C : SinglePermCert) (p : Bool) : Nat :=
  if p then G.numVerts else evenCount G C

theorem evenCount_le_numVerts (G : ParityGame) (C : SinglePermCert) :
    evenCount G C ≤ G.numVerts := by
  unfold evenCount
  exact Nat.le_trans (List.length_filter_le _ _) (by simp [ParityGame.verts])

/-- A rank bracket `[a, b] ⊆ [rLo, rHi)` is **closed** with respect to priority array `A` when:
- Every priority in `[a, b]` is strictly dominated by `A[a - 1]` (if `rLo < a`), preventing
  any vertex in `[a, b]` from legally back-jumping to `< a`;
- Every priority in `[a, b]` is weakly dominated by `A[b + 1]` (if `b + 1 < rHi`), preventing
  any back-edge from `j > b` from having an interior left barrier `a < L[j] ≤ b`. -/
structure ClosedBracket (A : Array Nat) (rLo rHi a b : Nat) : Prop where
  lo_le : rLo ≤ a
  a_le_b : a ≤ b
  hi_lt : b < rHi
  rHi_le : rHi ≤ A.size
  left_barrier : rLo < a → ∀ k, a ≤ k → k ≤ b → val A k < val A (a - 1)
  right_barrier : b + 1 < rHi → ∀ k, a ≤ k → k ≤ b → val A k ≤ val A (b + 1)

/-- Every Cartesian-spine `Box` contained in `[rLo, rHi)` is a `ClosedBracket`. -/
theorem ClosedBracket.of_box {A : Array Nat} {rLo rHi i a b : Nat}
    (hbox : Box A i a b) (hlo : rLo ≤ a) (hhi : b < rHi) (hsz : rHi ≤ A.size) :
    ClosedBracket A rLo rHi a b where
  lo_le := hlo
  a_le_b := Nat.le_trans hbox.lo hbox.hi
  hi_lt := hhi
  rHi_le := hsz
  left_barrier := fun ha k hk1 hk2 =>
    Nat.lt_of_le_of_lt (hbox.weak k hk1 hk2) (hbox.prev (by omega))
  right_barrier := fun hb k hk1 hk2 =>
    Nat.le_trans (hbox.weak k hk1 hk2) (hbox.next (by omega))

/-- **No-Interior-Barrier Lemma (`ClosedBracket.no_interior_barrier`)**:
For any rank `j ∈ (b, rHi)` with left bound `l`, either `l ≤ a` (so `A[j]` dominates the
entire bracket `[a, b]`) or `b < l` (so `j` cannot back-jump into `[a, b]` at all). -/
theorem ClosedBracket.no_interior_barrier {A : Array Nat} {rLo rHi a b j l : Nat}
    (hc : ClosedBracket A rLo rHi a b) (hj1 : b < j) (hj2 : j < rHi) (hl : LeftBound A j l) :
    l ≤ a ∨ b < l := by
  by_cases h1 : l ≤ a
  · exact Or.inl h1
  · by_cases h2 : b < l
    · exact Or.inr h2
    · exfalso
      have hbar := hl.barrier (by omega)
      have hrb := hc.right_barrier (by omega) (l - 1) (by omega) (by omega)
      have hins := hl.inside (b + 1) (by omega) (by omega)
      omega

/-- **No-Left-Exit Lemma (`ClosedBracket.no_left_exit`)**:
When `rLo < a`, every rank `r ∈ [a, b]` has left bound `a ≤ l`. -/
theorem ClosedBracket.no_left_exit {A : Array Nat} {rLo rHi a b r l : Nat}
    (hc : ClosedBracket A rLo rHi a b) (ha : rLo < a) (hr1 : a ≤ r) (hr2 : r ≤ b)
    (hl : LeftBound A r l) : a ≤ l := by
  by_cases h : a ≤ l
  · exact h
  · exfalso
    have hins := hl.inside (a - 1) (by omega) (by omega)
    have hlb := hc.left_barrier ha r hr1 hr2
    omega

private def rangeMaxAux (A : Array Nat) (s : Nat) : Nat → Nat
  | 0 => val A s
  | d + 1 => Nat.max (rangeMaxAux A s d) (val A (s + d + 1))

private theorem rangeMaxAux_spec (A : Array Nat) (s d : Nat) :
    (∀ k, s ≤ k → k ≤ s + d → val A k ≤ rangeMaxAux A s d) ∧
    (∃ k, s ≤ k ∧ k ≤ s + d ∧ val A k = rangeMaxAux A s d) := by
  induction d with
  | zero =>
    simp only [rangeMaxAux, Nat.add_zero]
    exact ⟨fun k hk1 hk2 => by rw [show k = s by omega]; exact Nat.le_refl _,
      ⟨s, Nat.le_refl _, Nat.le_refl _, rfl⟩⟩
  | succ d ih =>
    obtain ⟨hle, ⟨k0, hk0_1, hk0_2, hk0_eq⟩⟩ := ih
    simp only [rangeMaxAux]
    constructor
    · intro k hk1 hk2
      by_cases heq : k = s + d + 1
      · subst heq; exact Nat.le_max_right _ _
      · exact Nat.le_trans (hle k hk1 (by omega)) (Nat.le_max_left _ _)
    · by_cases hcmp : rangeMaxAux A s d ≤ val A (s + d + 1)
      · exact ⟨s + d + 1, by omega, by omega, (Nat.max_eq_right hcmp).symm⟩
      · exact ⟨k0, hk0_1, by omega, hk0_eq.trans (Nat.max_eq_left (by omega)).symm⟩

private def expandLoop (A : Array Nat) (rLo rHi a b M : Nat) : Nat → Nat × Nat
  | 0 => (a, b)
  | fuel + 1 =>
    if rLo < a && val A (a - 1) ≤ M then
      expandLoop A rLo rHi (a - 1) b M fuel
    else if b + 1 < rHi && val A (b + 1) < M then
      expandLoop A rLo rHi a (b + 1) M fuel
    else (a, b)

/-- Compute the unique minimal `ClosedBracket` inside `[rLo, rHi)` containing `[s, t]`
in `O(b - a)` operations. -/
def expandBracket (A : Array Nat) (rLo rHi s t : Nat) : Nat × Nat :=
  let M := rangeMaxAux A s (t - s)
  expandLoop A rLo rHi s t M (rHi - rLo)

private theorem expandLoop_spec (A : Array Nat) (rLo rHi : Nat) (hsz : rHi ≤ A.size) :
    ∀ (fuel a b M : Nat),
      rLo ≤ a → a ≤ b → b < rHi →
      (a - rLo) + (rHi - 1 - b) ≤ fuel →
      (∀ k, a ≤ k → k ≤ b → val A k ≤ M) →
      (∃ k, a ≤ k ∧ k ≤ b ∧ val A k = M) →
      let res := expandLoop A rLo rHi a b M fuel
      ClosedBracket A rLo rHi res.1 res.2 ∧ res.1 ≤ a ∧ b ≤ res.2 ∧
      ∀ a' b', ClosedBracket A rLo rHi a' b' → a' ≤ a → b ≤ b' → a' ≤ res.1 ∧ res.2 ≤ b' := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b M ha hab hb hfuel hle hex
    have haEq : a = rLo := by omega
    have hbEq : b + 1 = rHi := by omega
    simp only [expandLoop]
    refine ⟨⟨ha, hab, hb, hsz, fun h => by omega, fun h => by omega⟩, Nat.le_refl _, Nat.le_refl _, ?_⟩
    intro a' b' hc ha' hb'
    exact ⟨ha', hb'⟩
  | succ f ih =>
    intro a b M ha hab hb hfuel hle hex
    unfold expandLoop
    by_cases hL : rLo < a ∧ val A (a - 1) ≤ M
    · have hLb : (rLo < a && decide (val A (a - 1) ≤ M)) = true := by simp [hL.1, hL.2]
      simp only [hLb, ↓reduceIte]
      have hM' : ∀ k, a - 1 ≤ k → k ≤ b → val A k ≤ M := by
        intro k hk1 hk2
        by_cases heq : k = a - 1
        · subst heq; exact hL.2
        · exact hle k (by omega) hk2
      have hex' : ∃ k, a - 1 ≤ k ∧ k ≤ b ∧ val A k = M := by
        obtain ⟨k0, hk0_1, hk0_2, hk0_eq⟩ := hex
        exact ⟨k0, by omega, hk0_2, hk0_eq⟩
      have hrec := ih (a - 1) b M (by omega) (by omega) hb (by omega) hM' hex'
      refine ⟨hrec.1, by omega, hrec.2.2.1, ?_⟩
      intro a' b' hc ha' hb'
      have ha'_lt : a' ≤ a - 1 := by
        by_cases heq : a' = a
        · exfalso
          subst heq
          obtain ⟨k0, hk0_1, hk0_2, hk0_eq⟩ := hex
          have hbar := hc.left_barrier hL.1 k0 hk0_1 (Nat.le_trans hk0_2 hb')
          omega
        · omega
      exact hrec.2.2.2 a' b' hc ha'_lt hb'
    · have hLb : (rLo < a && decide (val A (a - 1) ≤ M)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : rLo < a
        · exact Or.inr (fun h2 => hL ⟨h1, h2⟩)
        · exact Or.inl h1
      simp only [hLb, Bool.false_eq_true, ↓reduceIte]
      by_cases hR : b + 1 < rHi ∧ val A (b + 1) < M
      · have hRb : (b + 1 < rHi && decide (val A (b + 1) < M)) = true := by simp [hR.1, hR.2]
        simp only [hRb, ↓reduceIte]
        have hM' : ∀ k, a ≤ k → k ≤ b + 1 → val A k ≤ M := by
          intro k hk1 hk2
          by_cases heq : k = b + 1
          · subst heq; exact Nat.le_of_lt hR.2
          · exact hle k hk1 (by omega)
        have hex' : ∃ k, a ≤ k ∧ k ≤ b + 1 ∧ val A k = M := by
          obtain ⟨k0, hk0_1, hk0_2, hk0_eq⟩ := hex
          exact ⟨k0, hk0_1, by omega, hk0_eq⟩
        have hrec := ih a (b + 1) M ha (by omega) hR.1 (by omega) hM' hex'
        refine ⟨hrec.1, hrec.2.1, by omega, ?_⟩
        intro a' b' hc ha' hb'
        have hb'_gt : b + 1 ≤ b' := by
          by_cases heq : b' = b
          · exfalso
            subst heq
            obtain ⟨k0, hk0_1, hk0_2, hk0_eq⟩ := hex
            have hbar := hc.right_barrier hR.1 k0 (Nat.le_trans ha' hk0_1) hk0_2
            omega
          · omega
        exact hrec.2.2.2 a' b' hc ha' hb'_gt
      · have hRb : (b + 1 < rHi && decide (val A (b + 1) < M)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases h1 : b + 1 < rHi
          · exact Or.inr (fun h2 => hR ⟨h1, h2⟩)
          · exact Or.inl h1
        simp only [hRb, Bool.false_eq_true, ↓reduceIte]
        have hcb : ClosedBracket A rLo rHi a b := by
          refine ⟨ha, hab, hb, hsz, ?_, ?_⟩
          · intro h1 k hk1 hk2
            have hnot : ¬ (val A (a - 1) ≤ M) := fun h2 => hL ⟨h1, h2⟩
            have := hle k hk1 hk2; omega
          · intro h1 k hk1 hk2
            have hnot : ¬ (val A (b + 1) < M) := fun h2 => hR ⟨h1, h2⟩
            have := hle k hk1 hk2; omega
        exact ⟨hcb, Nat.le_refl _, Nat.le_refl _, fun _ _ _ ha' hb' => ⟨ha', hb'⟩⟩

/-- **`expandBracket` Closure & Minimality Theorem**:
`expandBracket A rLo rHi s t` returns the unique minimal `ClosedBracket` inside `[rLo, rHi)`
covering `[s, t]`. -/
theorem expandBracket_spec (A : Array Nat) {rLo rHi s t : Nat}
    (hs : rLo ≤ s) (hst : s ≤ t) (ht : t < rHi) (hsz : rHi ≤ A.size) :
    let res := expandBracket A rLo rHi s t
    ClosedBracket A rLo rHi res.1 res.2 ∧ res.1 ≤ s ∧ t ≤ res.2 ∧
    ∀ a' b', ClosedBracket A rLo rHi a' b' → a' ≤ s → t ≤ b' → a' ≤ res.1 ∧ res.2 ≤ b' := by
  obtain ⟨hle, hex⟩ := rangeMaxAux_spec A s (t - s)
  rw [Nat.add_sub_of_le hst] at hle hex
  exact expandLoop_spec A rLo rHi hsz (rHi - rLo) s t (rangeMaxAux A s (t - s))
    hs hst ht (by omega) hle hex

/-! ### 1.3 Localized Sub-Game Extraction & `O(b - a)` Rank Splicing -/

private def bracketSubGameRows (G' : ParityGame) (C : SinglePermCert) (inv : Array Nat)
    (p : Bool) (a b : Nat) : List Evaluation.Row :=
  let m := b - a + 1
  let rows : List Evaluation.Row := (List.range m).map fun i =>
    let u := val inv (a + i)
    let localDst := (G'.adj u).filterMap fun w =>
      if a ≤ C.r w && C.r w ≤ b then some (C.r w - a)
      else if C.w w == p && b < C.r w then some m
      else none
    { player := G'.own u, prio := G'.pr u, dst := localDst }
  rows ++ [Evaluation.Row.mk (!p) 0 []]

/-- Build the induced `(b - a + 2)`-vertex sub-game on rank bracket `[a, b]` of winning
region `p`, adding a single terminal win-sink `m = b - a + 1` (owned by `!p` with empty
adjacency row) to absorb all strictly forward escapes `> b` into region `p`. -/
def buildBracketSubGame (G' : ParityGame) (C : SinglePermCert) (inv : Array Nat)
    (p : Bool) (a b : Nat) : ParityGame :=
  Evaluation.csr (bracketSubGameRows G' C inv p a b)

private theorem buildBracketSubGame_wf (G' : ParityGame) (C : SinglePermCert) (inv : Array Nat)
    (p : Bool) (a b : Nat) : (buildBracketSubGame G' C inv p a b).WF :=
  Evaluation.csr_wf _

private theorem buildBracketSubGame_numVerts (G' : ParityGame) (C : SinglePermCert)
    (inv : Array Nat) (p : Bool) (a b : Nat) :
    (buildBracketSubGame G' C inv p a b).numVerts = (b - a + 1) + 1 := by
  simp [buildBracketSubGame, bracketSubGameRows, Evaluation.csr_numVerts]

private theorem buildBracketSubGame_own_lt (G' : ParityGame) (C : SinglePermCert)
    (inv : Array Nat) (p : Bool) (a b i : Nat) (hi : i < b - a + 1) :
    (buildBracketSubGame G' C inv p a b).own i = G'.own (val inv (a + i)) := by
  have hlen : i < (bracketSubGameRows G' C inv p a b).length := by
    simp [bracketSubGameRows]; omega
  have h := Evaluation.csr_own (bracketSubGameRows G' C inv p a b) hlen
  change (buildBracketSubGame G' C inv p a b).own i = _ at h
  rw [h]
  unfold bracketSubGameRows at hlen ⊢; dsimp only at hlen ⊢
  rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hi)]
  simp only [List.getElem_map, List.getElem_range]

private theorem buildBracketSubGame_pr_lt (G' : ParityGame) (C : SinglePermCert)
    (inv : Array Nat) (p : Bool) (a b i : Nat) (hi : i < b - a + 1) :
    (buildBracketSubGame G' C inv p a b).pr i = G'.pr (val inv (a + i)) := by
  have hlen : i < (bracketSubGameRows G' C inv p a b).length := by
    simp [bracketSubGameRows]; omega
  have h := Evaluation.csr_pr (bracketSubGameRows G' C inv p a b) hlen
  change (buildBracketSubGame G' C inv p a b).pr i = _ at h
  rw [h]
  unfold bracketSubGameRows at hlen ⊢; dsimp only at hlen ⊢
  rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hi)]
  simp only [List.getElem_map, List.getElem_range]

private theorem buildBracketSubGame_adj_lt (G' : ParityGame) (C : SinglePermCert)
    (inv : Array Nat) (p : Bool) (a b i : Nat) (hi : i < b - a + 1) (t : Nat) :
    t ∈ (buildBracketSubGame G' C inv p a b).adj i ↔
      (t < b - a + 1 ∧ ∃ w ∈ G'.adj (val inv (a + i)), a ≤ C.r w ∧ C.r w ≤ b ∧ C.r w - a = t) ∨
      (t = b - a + 1 ∧ ∃ w ∈ G'.adj (val inv (a + i)), C.w w = p ∧ b < C.r w) := by
  have hlen : i < (bracketSubGameRows G' C inv p a b).length := by
    simp [bracketSubGameRows]; omega
  have h := Evaluation.csr_adj (bracketSubGameRows G' C inv p a b) hlen
  change (buildBracketSubGame G' C inv p a b).adj i = _ at h
  rw [h]
  unfold bracketSubGameRows at hlen ⊢; dsimp only at hlen ⊢
  rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hi)]
  simp only [List.getElem_map, List.getElem_range, List.length_append, List.length_map,
    List.length_range, List.length_singleton, List.mem_filter, List.mem_filterMap,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨w, hw, hfm⟩, _⟩
    split at hfm <;> rename_i h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      cases hfm
      exact Or.inl ⟨by omega, w, hw, h1.1, h1.2, rfl⟩
    · split at hfm <;> rename_i h2
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
        cases hfm
        exact Or.inr ⟨rfl, w, hw, h2.1, h2.2⟩
      · cases hfm
  · rintro (⟨hlt, w, hw, ha1, hb1, rfl⟩ | ⟨rfl, w, hw, hwp, hbw⟩)
    · refine ⟨⟨w, hw, ?_⟩, by omega⟩
      have hc : (decide (a ≤ C.r w) && decide (C.r w ≤ b)) = true := by simp [ha1, hb1]
      simp [hc]
    · refine ⟨⟨w, hw, ?_⟩, by omega⟩
      have hc1 : (decide (a ≤ C.r w) && decide (C.r w ≤ b)) = false := by
        simp [Nat.not_le_of_gt hbw]
      have hc2 : (C.w w == p && decide (b < C.r w)) = true := by simp [hwp, hbw]
      simp [hc1, hc2]

/-- Remove rank `rm` from `[0, m]` and compact the remaining `m` ranks order-preservingly
into `[0, m - 1]`. -/
def compactRank (rm r : Nat) : Nat :=
  if r < rm then r else r - 1

private theorem compactRank_lt {m rm r : Nat} (hr : r ≤ m) (hrm : rm ≤ m) (hne : r ≠ rm) :
    compactRank rm r < m := by
  unfold compactRank; split <;> omega

private theorem compactRank_lt_iff {rm r₁ r₂ : Nat} (h1 : r₁ ≠ rm) (h2 : r₂ ≠ rm) :
    compactRank rm r₁ < compactRank rm r₂ ↔ r₁ < r₂ := by
  unfold compactRank; split <;> split <;> omega

private theorem compactRank_inj {rm r₁ r₂ : Nat} (h1 : r₁ ≠ rm) (h2 : r₂ ≠ rm)
    (heq : compactRank rm r₁ = compactRank rm r₂) : r₁ = r₂ := by
  unfold compactRank at heq; split at heq <;> split at heq <;> omega

/-- Patch exactly `k` entries `val inv (a + 0), ..., val inv (a + k - 1)` of `arr` in `O(k)`
in-place array updates, leaving all entries outside `[a, a + k - 1]` untouched. -/
def patchBracketArr (arr : Array Nat) (inv : Array Nat) (a : Nat)
    (f : Nat → Nat) : Nat → Array Nat
  | 0 => arr
  | k + 1 => (patchBracketArr arr inv a f k).setIfInBounds (val inv (a + k)) (f k)

private theorem patchBracketArr_size (arr inv : Array Nat) (a : Nat) (f : Nat → Nat) (k : Nat) :
    (patchBracketArr arr inv a f k).size = arr.size := by
  induction k with
  | zero => rfl
  | succ k ih => simp [patchBracketArr, ih]

private theorem patchBracketArr_read {G : ParityGame} {C : SinglePermCert}
    (hvalid : checkParitySinglePerm G C = true)
    (arr : Array Nat) (hsz : arr.size = G.numVerts)
    (a : Nat) (f : Nat → Nat) (k : Nat) (hk : a + k ≤ G.numVerts)
    (x : Nat) (hx : x < G.numVerts) :
    val (patchBracketArr arr (inverse G C) a f k) x =
      if a ≤ C.r x ∧ C.r x < a + k then f (C.r x - a) else val arr x := by
  induction k with
  | zero =>
    simp only [patchBracketArr, Nat.add_zero]
    rw [ite_eq_right (by omega)]
  | succ k ih =>
    have hprev := ih (by omega)
    have hidx := inverse_in_bounds hvalid (r := a + k) (by omega)
    change ((patchBracketArr arr (inverse G C) a f k).setIfInBounds (val (inverse G C) (a + k)) (f k))[x]?.getD 0 = _
    rw [Array.getElem?_setIfInBounds, patchBracketArr_size, hsz]
    by_cases heq : val (inverse G C) (a + k) = x
    · have hrx : C.r x = a + k := by rw [← heq]; exact hidx.2
      simp only [heq, hx, ↓reduceIte, Option.getD_some]
      rw [ite_eq_left (by omega : a ≤ C.r x ∧ C.r x < a + (k + 1))]
      simp [hrx]
    · rw [ite_eq_right heq]
      change val (patchBracketArr arr (inverse G C) a f k) x = _
      rw [hprev]
      have hne : C.r x ≠ a + k := by
        intro hrx
        have hloc := (check_iff.mp hvalid).2.2 x hx
        exact heq (hrx ▸ hloc.2.1)
      by_cases h1 : a ≤ C.r x ∧ C.r x < a + k
      · rw [ite_eq_left h1, ite_eq_left (by omega : a ≤ C.r x ∧ C.r x < a + (k + 1))]
      · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ (a ≤ C.r x ∧ C.r x < a + (k + 1)))]

/-- Localized Cartesian sub-interval splicing: solves only the `(b - a + 2)`-vertex induced
sub-game on rank bracket `[a, b]` of region `p`. If all `b - a + 1` vertices retain winner
`p`, patches only those `b - a + 1` entries of `C.rank` and `C.choice` in `O(b - a)` time
and returns `some C'`; otherwise returns `none` (signaling a winner flip). -/
def spliceIntervalCertifying (G' : ParityGame) (C : SinglePermCert) (inv : Array Nat)
    (p : Bool) (a b : Nat) : Option SinglePermCert :=
  let m := b - a + 1
  let subGame := buildBracketSubGame G' C inv p a b
  let subC := solveParityCertifying subGame
  let allKeep := (List.range (m + 1)).all fun i => subC.w i == p
  if allKeep then
    let rm := subC.r m
    -- Compute `newChoice` BEFORE `newRank` so `C.rank` is last-used during `patchBracketArr`
    -- (allowing in-place mutation of `C.rank` when `C` is uniquely owned).
    let newChoice := patchBracketArr C.choice inv a (fun i =>
      let u := val inv (a + i)
      if G'.own u == p then
        let t := subC.move i
        if t < m then val inv (a + t)
        else ((G'.adj u).find? fun w => C.w w == p && b < C.r w).getD 0
      else C.move u) m
    let newRank := patchBracketArr C.rank inv a (fun i => a + compactRank rm (subC.r i)) m
    some ⟨C.win, newChoice, newRank⟩
  else none

/-- **Localized Bracket Splicing Soundness Theorem (`spliceIntervalCertifying_extension_sound`)**:
For ANY graph `G'` satisfying `AddedEdgesSpec G ΔE G'` (whether built by `addEdges` or by an
`O(n + m + |ΔE|)` CSR updater), whenever `[a, b]` is a closed rank bracket in region `p`
covering all failing edges of `ΔE` and `spliceIntervalCertifying` succeeds with `some C'`, then:
1. `C'` is accepted by `checkParitySinglePerm G' C'`,
2. `C'.win = C.win`, and
3. Every vertex outside `[a, b]` keeps its exact rank and strategy choice untouched! -/
theorem spliceIntervalCertifying_extension_sound (G G' : ParityGame) (C : SinglePermCert)
    (ΔE : List (Nat × Nat)) (p : Bool) (a b : Nat)
    (hG' : AddedEdgesSpec G ΔE G')
    (hvalid : checkParitySinglePerm G C = true)
    (hcb : ClosedBracket (priorities G C) (regionLo G C p) (regionHi G C p) a b)
    (hcover : ∀ e ∈ ΔE, fastAcceptEdge G C (bounds G C) e = false →
      e.1 < G.numVerts ∧ e.2 < G.numVerts ∧
      a ≤ C.r e.1 ∧ C.r e.1 ≤ b ∧ a ≤ C.r e.2 ∧ C.r e.2 ≤ b)
    {C' : SinglePermCert}
    (hsplice : spliceIntervalCertifying G' C (inverse G C) p a b = some C') :
    checkParitySinglePerm G' C' = true ∧
    C'.win = C.win ∧
    (∀ x, x < G.numVerts → ¬ (a ≤ C.r x ∧ C.r x ≤ b) → C'.r x = C.r x ∧ C'.move x = C.move x) := by
  let m := b - a + 1
  let subGame := buildBracketSubGame G' C (inverse G C) p a b
  obtain ⟨hwf, hsz, hloc⟩ := check_iff.mp hvalid
  have hwf' : G'.WF := hG'.wf
  have hn : G'.numVerts = G.numVerts := hG'.numVerts
  have hsubOk : checkParitySinglePerm subGame (solveParityCertifying subGame) = true :=
    solveParityCertifying_complete (buildBracketSubGame_wf G' C (inverse G C) p a b)
  unfold spliceIntervalCertifying at hsplice
  dsimp only at hsplice
  change (let subC := solveParityCertifying subGame;
      if (List.range (m + 1)).all (fun i => subC.w i == p) then
        some { win := C.win,
               choice := patchBracketArr C.choice (inverse G C) a (fun i =>
                 let u := val (inverse G C) (a + i)
                 if G'.own u == p then
                   let t := subC.move i
                   if t < m then val (inverse G C) (a + t)
                   else ((G'.adj u).find? fun w => C.w w == p && b < C.r w).getD 0
                 else C.move u) m,
               rank := patchBracketArr C.rank (inverse G C) a
                 (fun i => a + compactRank (subC.r m) (subC.r i)) m }
      else none) = some C' at hsplice
  dsimp only at hsplice
  generalize solveParityCertifying subGame = subC at hsubOk hsplice
  have hsubSz : subGame.numVerts = m + 1 := buildBracketSubGame_numVerts G' C (inverse G C) p a b
  have hsubLoc := (check_iff.mp hsubOk).2.2
  have hab : a ≤ b := hcb.a_le_b
  have hb_lt_n : b < G.numVerts := by
    have h1 := hcb.hi_lt
    have h2 := evenCount_le_numVerts G C
    unfold regionHi at h1; split at h1 <;> omega
  have ham : a + m ≤ G.numVerts := by omega
  have hallKeep : ∀ i, i < m + 1 → subC.w i = p := by
    split at hsplice
    · rename_i h
      intro i hi
      exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    · cases hsplice
  have hC'eq : C' = ⟨C.win,
      patchBracketArr C.choice (inverse G C) a (fun i =>
        let u := val (inverse G C) (a + i)
        if G'.own u == p then
          let t := subC.move i
          if t < m then val (inverse G C) (a + t)
          else ((G'.adj u).find? fun w => C.w w == p && b < C.r w).getD 0
        else C.move u) m,
      patchBracketArr C.rank (inverse G C) a (fun i => a + compactRank (subC.r m) (subC.r i)) m⟩ := by
    have hallb : ((List.range (m + 1)).all fun i => subC.w i == p) = true :=
      List.all_eq_true.mpr fun i hi => beq_iff_eq.mpr (hallKeep i (List.mem_range.mp hi))
    rw [ite_eq_left hallb] at hsplice
    cases hsplice; rfl
  have hwinEq : C'.win = C.win := by rw [hC'eq]
  have hwEq : ∀ x, C'.w x = C.w x := fun x => by simp only [SinglePermCert.w, hwinEq]
  have hsized' : Sized G' C' := by
    rw [hC'eq]
    exact ⟨hn.symm ▸ hsz.1, (patchBracketArr_size ..).trans (hsz.2.1.trans hn.symm),
      (patchBracketArr_size ..).trans (hsz.2.2.trans hn.symm)⟩
  have hiffB : ∀ x, (a ≤ C.r x ∧ C.r x < a + m) ↔ (a ≤ C.r x ∧ C.r x ≤ b) := fun x => by omega
  have hrRead : ∀ x, x < G.numVerts →
      C'.r x = if a ≤ C.r x ∧ C.r x ≤ b then a + compactRank (subC.r m) (subC.r (C.r x - a)) else C.r x := by
    intro x hx
    have hrd := patchBracketArr_read hvalid C.rank hsz.2.2 a
      (fun i => a + compactRank (subC.r m) (subC.r i)) m ham x hx
    change val C'.rank x = _
    rw [hC'eq, hrd]
    by_cases hB : a ≤ C.r x ∧ C.r x ≤ b
    · rw [ite_eq_left ((hiffB x).mpr hB), ite_eq_left hB]
    · rw [ite_eq_right (fun h => hB ((hiffB x).mp h)), ite_eq_right hB]; rfl
  have hmvRead : ∀ x, x < G.numVerts →
      C'.move x = if a ≤ C.r x ∧ C.r x ≤ b then
        if G'.own x == p then
          let t := subC.move (C.r x - a)
          if t < m then val (inverse G C) (a + t)
          else ((G'.adj x).find? fun w => C.w w == p && b < C.r w).getD 0
        else C.move x
      else C.move x := by
    intro x hx
    have hrd := patchBracketArr_read hvalid C.choice hsz.2.1 a
      (fun i =>
        let u := val (inverse G C) (a + i)
        if G'.own u == p then
          let t := subC.move i
          if t < m then val (inverse G C) (a + t)
          else ((G'.adj u).find? fun w => C.w w == p && b < C.r w).getD 0
        else C.move u) m ham x hx
    change val C'.choice x = _
    rw [hC'eq, hrd]
    by_cases hB : a ≤ C.r x ∧ C.r x ≤ b
    · rw [ite_eq_left ((hiffB x).mpr hB), ite_eq_left hB]
      have hu : val (inverse G C) (a + (C.r x - a)) = x := by
        rw [Nat.add_sub_of_le hB.1]
        exact (hloc x hx).2.1
      dsimp only; rw [hu]
    · rw [ite_eq_right (fun h => hB ((hiffB x).mp h)), ite_eq_right hB]; rfl
  clear hC'eq hsplice
  have houtTouch : ∀ x, x < G.numVerts → ¬ (a ≤ C.r x ∧ C.r x ≤ b) →
      C'.r x = C.r x ∧ C'.move x = C.move x := by
    intro x hx hnot
    exact ⟨by rw [hrRead x hx, ite_eq_right hnot], by rw [hmvRead x hx, ite_eq_right hnot]⟩
  -- Helper: vertices inside `[a, b]` stay inside `[a, b]`, and `C'.r` is a bijection on `[0, n)`.
  have hsubNe : ∀ i, i < m → subC.r i ≠ subC.r m := by
    intro i hi heq
    have := rank_injective hsubOk (by rw [hsubSz]; omega) (by rw [hsubSz]; omega) heq
    omega
  have hrmLe : subC.r m ≤ m := by
    have := (hsubLoc m (by rw [hsubSz]; omega)).1; omega
  have hrInB : ∀ x, x < G.numVerts → a ≤ C.r x → C.r x ≤ b → a ≤ C'.r x ∧ C'.r x ≤ b := by
    intro x hx ha1 hb1
    rw [hrRead x hx, ite_eq_left ⟨ha1, hb1⟩]
    have hi : C.r x - a < m := by omega
    have hrlt : subC.r (C.r x - a) ≤ m := by
      have := (hsubLoc (C.r x - a) (by rw [hsubSz]; omega)).1; omega
    have hclt := compactRank_lt hrlt hrmLe (hsubNe _ hi)
    omega
  have hrLt : ∀ x, x < G.numVerts → C'.r x < G.numVerts := by
    intro x hx
    by_cases hB : a ≤ C.r x ∧ C.r x ≤ b
    · have := hrInB x hx hB.1 hB.2; omega
    · rw [(houtTouch x hx hB).1]; exact (hloc x hx).1
  have hrInj : ∀ x, x < G.numVerts → ∀ y, y < G.numVerts → C'.r x = C'.r y → x = y := by
    intro x hx y hy heq
    by_cases hBx : a ≤ C.r x ∧ C.r x ≤ b <;> by_cases hBy : a ≤ C.r y ∧ C.r y ≤ b
    · rw [hrRead x hx, ite_eq_left hBx, hrRead y hy, ite_eq_left hBy] at heq
      have hix : C.r x - a < m := by omega
      have hiy : C.r y - a < m := by omega
      have hcr : compactRank (subC.r m) (subC.r (C.r x - a)) =
          compactRank (subC.r m) (subC.r (C.r y - a)) := by omega
      have hsr := compactRank_inj (hsubNe _ hix) (hsubNe _ hiy) hcr
      have hidx := rank_injective hsubOk (by rw [hsubSz]; omega) (by rw [hsubSz]; omega) hsr
      exact rank_injective hvalid hx hy (by omega)
    · have h1 := hrInB x hx hBx.1 hBx.2
      rw [(houtTouch y hy hBy).1] at heq
      omega
    · have h1 := hrInB y hy hBy.1 hBy.2
      rw [(houtTouch x hx hBx).1] at heq
      omega
    · rw [(houtTouch x hx hBx).1, (houtTouch y hy hBy).1] at heq
      exact rank_injective hvalid hx hy heq
  have hinv' : ∀ x, x < G.numVerts → val (inverse G' C') (C'.r x) = x := by
    intro x hx
    unfold inverse
    rw [hn]
    exact scatter_read (G := G) hrLt hrInj G.numVerts (Nat.le_refl _) hx
  have hcutEq : evenCount G' C' = evenCount G C := by
    simp only [evenCount, ParityGame.verts, hn, hwEq]
  have hregionW : ∀ x, x < G.numVerts → a ≤ C.r x → C.r x ≤ b → C.w x = p := by
    intro x hx ha1 hb1
    have hwx := (hloc x hx).2.2.1
    rw [hwx]
    have hlo := hcb.lo_le
    have hhi := hcb.hi_lt
    cases hp : p
    · simp only [hp, regionLo, regionHi, Bool.false_eq_true, ↓reduceIte] at hlo hhi
      exact decide_eq_false (by omega)
    · simp only [hp, regionLo, regionHi, ↓reduceIte] at hlo hhi
      exact decide_eq_true (by omega)
  -- Helper: relate `priorities G' C'` at any rank `k < G.numVerts` to `G.pr` of the unique vertex with `C'.r z = k`.
  have hinv'Surj : ∀ k, k < G.numVerts → ∃ z, z < G.numVerts ∧ C'.r z = k := by
    intro k hk
    have hperm := ranks_perm (G := G) (C := C') hrLt hrInj
    have hmem : k ∈ G.verts.map C'.r := hperm.mem_iff.mpr (List.mem_range.mpr hk)
    obtain ⟨z, hz, hrz⟩ := List.mem_map.mp hmem
    exact ⟨z, List.mem_range.mp hz, hrz⟩
  have hpr'Outside : ∀ k, k < G.numVerts → ¬ (a ≤ k ∧ k ≤ b) →
      val (priorities G' C') k = val (priorities G C) k := by
    intro k hk hnot
    let z := val (inverse G C) k
    obtain ⟨hz, hrz⟩ := inverse_in_bounds hvalid hk
    have hnotz : ¬ (a ≤ C.r z ∧ C.r z ≤ b) := by rw [hrz]; exact hnot
    have hrz' : C'.r z = k := (houtTouch z hz hnotz).1.trans hrz
    have h1 : val (priorities G' C') k = G'.pr z := by
      rw [← hrz', readPr (G := G') (C := C') (hn.symm ▸ hrLt z hz) (hinv' z hz)]
    have h2 : val (priorities G C) k = G.pr z := by
      rw [← hrz, readPr (G := G) (C := C) (hloc z hz).1 (hloc z hz).2.1]
    rw [h1, hG'.pr hz, h2]
  have hpr'Inside : ∀ k, a ≤ k → k ≤ b →
      ∃ z, z < G.numVerts ∧ a ≤ C.r z ∧ C.r z ≤ b ∧ C'.r z = k ∧
        val (priorities G' C') k = G.pr z := by
    intro k hk1 hk2
    obtain ⟨z, hz, hrz'⟩ := hinv'Surj k (by omega)
    have hBz : a ≤ C.r z ∧ C.r z ≤ b := by
      by_cases hB : a ≤ C.r z ∧ C.r z ≤ b
      · exact hB
      · exfalso; rw [(houtTouch z hz hB).1] at hrz'; omega
    refine ⟨z, hz, hBz.1, hBz.2, hrz', ?_⟩
    rw [← hrz', readPr (G := G') (C := C') (hn.symm ▸ hrLt z hz) (hinv' z hz), hG'.pr hz]
  -- Helper: `bound_iff` for `G'` and `C'`.
  have hbound' : ∀ v, v < G.numVerts → ∀ j, j ≤ C'.r v →
      (val (bounds G' C') (C'.r v) ≤ j ↔
        ∀ k, j ≤ k → k ≤ C'.r v → val (priorities G' C') k ≤ G'.pr v) := by
    intro v hv j hj
    have hlb := (stack_spec (priorities G' C')).2 (C'.r v) (by rw [priorities_size, hn]; exact hrLt v hv)
    rw [← readPr (G := G') (C := C') (hn.symm ▸ hrLt v hv) (hinv' v hv)]
    exact hlb.iff hj
  -- Helper: `Legal` transfer for an edge `(v → w)` with `v ∉ B` that already satisfied `Legal G C (bounds G C) v w`.
  have hlegalOutside : ∀ v w, v < G.numVerts → w < G.numVerts →
      ¬ (a ≤ C.r v ∧ C.r v ≤ b) → Legal G C (bounds G C) v w →
      Legal G' C' (bounds G' C') v w := by
    intro v w hv hw hnotV hleg
    have hrvEq : C'.r v = C.r v := (houtTouch v hv hnotV).1
    refine ⟨by rw [hwEq, hwEq]; exact hleg.1, ?_⟩
    rcases hleg.2 with hfwd | ⟨hside, hlb⟩
    · left
      rw [hrvEq]
      by_cases hBw : a ≤ C.r w ∧ C.r w ≤ b
      · have h1 := hrInB w hw hBw.1 hBw.2
        have hlt : C.r v < a := by omega
        omega
      · rw [(houtTouch w hw hBw).1]; exact hfwd
    · by_cases hfwd' : C'.r v < C'.r w
      · exact Or.inl hfwd'
      · right
        refine ⟨by rw [hG'.pr hv, hwEq]; exact hside, ?_⟩
        rw [hbound' v hv (C'.r w) (Nat.le_of_not_lt hfwd')]
        rw [hG'.pr hv, hrvEq]
        have hback : C.r w ≤ C.r v := by
          by_cases hBw : a ≤ C.r w ∧ C.r w ≤ b
          · have h1 := hrInB w hw hBw.1 hBw.2; omega
          · rw [(houtTouch w hw hBw).1] at hfwd'; omega
        have hdomG : ∀ k, val (bounds G C) (C.r v) ≤ k → k ≤ C.r v →
            val (priorities G C) k ≤ G.pr v := by
          have hl := (stack_spec (priorities G C)).2 (C.r v) (by rw [priorities_size]; exact (hloc v hv).1)
          rw [← readPr (hloc v hv).1 (hloc v hv).2.1]
          exact hl.inside
        have hvrLt : C.r v < G.numVerts := (hloc v hv).1
        by_cases hltA : C.r v < a
        · -- Both `v` and `w` are strictly `< a`, completely disjoint from `[a, b]`!
          have hnotW : ¬ (a ≤ C.r w ∧ C.r w ≤ b) := by omega
          rw [(houtTouch w hw hnotW).1]
          intro k hk1 hk2
          rw [hpr'Outside k (by omega) (by omega)]
          exact hdomG k (Nat.le_trans hlb hk1) hk2
        · -- `b < C.r v`!
          have hgtB : b < C.r v := by omega
          by_cases hsameP : C.w v = p
          · -- `v` is in region `p` with `b < C.r v < regionHi G C p`!
            have hvLtHi : C.r v < regionHi G C p := by
              have hwv := (hloc v hv).2.2.1
              rw [hsameP] at hwv
              cases hp : p
              · rw [hp] at hwv
                have hnot := of_decide_eq_false hwv.symm
                simp only [regionHi, Bool.false_eq_true, ↓reduceIte]; omega
              · simp only [regionHi, ↓reduceIte]; exact hvrLt
            by_cases hwb : b < C.r w
            · have hnotW : ¬ (a ≤ C.r w ∧ C.r w ≤ b) := by omega
              rw [(houtTouch w hw hnotW).1]
              intro k hk1 hk2
              rw [hpr'Outside k (by omega) (by omega)]
              exact hdomG k (Nat.le_trans hlb hk1) hk2
            · -- `C.r w ≤ b`, so `val (bounds G C) (C.r v) ≤ C.r w ≤ b`!
              -- By `ClosedBracket.no_interior_barrier`, `val (bounds G C) (C.r v) ≤ a`!
              have hlbV : LeftBound (priorities G C) (C.r v) (val (bounds G C) (C.r v)) :=
                (stack_spec (priorities G C)).2 (C.r v) (by rw [priorities_size]; exact hvrLt)
              have hno := hcb.no_interior_barrier hgtB hvLtHi hlbV
              have hleA : val (bounds G C) (C.r v) ≤ a := hno.resolve_right (by omega)
              intro k hk1 hk2
              by_cases hkB : a ≤ k ∧ k ≤ b
              · obtain ⟨z, hz, hz1, hz2, _, hprz⟩ := hpr'Inside k hkB.1 hkB.2
                rw [hprz, ← readPr (hloc z hz).1 (hloc z hz).2.1]
                exact hdomG (C.r z) (by omega) (by omega)
              · rw [hpr'Outside k (by omega) hkB]
                have hkle : val (bounds G C) (C.r v) ≤ k := by
                  by_cases hBw : a ≤ C.r w ∧ C.r w ≤ b
                  · have := hrInB w hw hBw.1 hBw.2; omega
                  · rw [(houtTouch w hw hBw).1] at hk1; omega
                exact hdomG k hkle hk2
          · -- `v` is in the OTHER winning region `!p`, so `C.r w` is also in `!p` (hence `> b`!)!
            have hnotW : ¬ (a ≤ C.r w ∧ C.r w ≤ b) := by
              intro hBw
              have hwp := hregionW w hw hBw.1 hBw.2
              exact hsameP (hleg.1.symm.trans hwp)
            have hwb : b < C.r w := by
              have hww := (hloc w hw).2.2.1
              have hlo := hcb.lo_le; have hhi := hcb.hi_lt
              have hwp : C.w w ≠ p := fun h => hsameP (hleg.1.symm.trans h)
              cases hp : p <;> cases hcw : C.w w
              · exact absurd rfl (hp ▸ hcw ▸ hwp)
              · simp only [regionHi, hp, Bool.false_eq_true, ↓reduceIte] at hhi
                rw [hcw] at hww
                have := of_decide_eq_true hww.symm; omega
              · simp only [regionLo, hp, ↓reduceIte] at hlo
                rw [hcw] at hww
                have hlt := of_decide_eq_false hww.symm
                -- Wait: if `p = true` and `C.w v = false`, then `C.r v < cut ≤ a ≤ b`, contradicting `b < C.r v`!
                have hwv := (hloc v hv).2.2.1
                rw [← hleg.1, hcw] at hwv
                have hltv := of_decide_eq_false hwv.symm
                omega
              · exact absurd rfl (hp ▸ hcw ▸ hwp)
            rw [(houtTouch w hw hnotW).1]
            intro k hk1 hk2
            rw [hpr'Outside k (by omega) (by omega)]
            exact hdomG k (Nat.le_trans hlb hk1) hk2
  -- Helper: `Legal` transfer for an internal bracket move `i → t` (`i, t < m`) accepted by `subC`.
  have hlegalInside : ∀ i t, i < m → t < m →
      Legal subGame subC (bounds subGame subC) i t →
      Legal G' C' (bounds G' C') (val (inverse G C) (a + i)) (val (inverse G C) (a + t)) := by
    intro i t hi ht hsubLeg
    have hu := inverse_in_bounds hvalid (r := a + i) (by omega)
    have hw := inverse_in_bounds hvalid (r := a + t) (by omega)
    let u := val (inverse G C) (a + i)
    let w := val (inverse G C) (a + t)
    have hru : C.r u = a + i := hu.2
    have hrw : C.r w = a + t := hw.2
    have hBu : a ≤ C.r u ∧ C.r u ≤ b := ⟨by omega, by omega⟩
    have hBw : a ≤ C.r w ∧ C.r w ≤ b := ⟨by omega, by omega⟩
    have hwu : C.w u = p := hregionW u hu.1 hBu.1 hBu.2
    have hww : C.w w = p := hregionW w hw.1 hBw.1 hBw.2
    have hru' : C'.r u = a + compactRank (subC.r m) (subC.r i) := by
      rw [hrRead u hu.1, ite_eq_left hBu, hru, Nat.add_sub_cancel_left]
    have hrw' : C'.r w = a + compactRank (subC.r m) (subC.r t) := by
      rw [hrRead w hw.1, ite_eq_left hBw, hrw, Nat.add_sub_cancel_left]
    refine ⟨by rw [hwEq, hwEq, hwu, hww], ?_⟩
    rcases hsubLeg.2 with hfwd | ⟨hside, hlb⟩
    · left
      rw [hru', hrw']
      have := (compactRank_lt_iff (hsubNe i hi) (hsubNe t ht)).mpr hfwd
      omega
    · by_cases hfwd' : C'.r u < C'.r w
      · exact Or.inl hfwd'
      · right
        have hprU : subGame.pr i = G'.pr u := buildBracketSubGame_pr_lt G' C (inverse G C) p a b i hi
        have hsw : subC.w i = p := hallKeep i (by omega)
        refine ⟨by rw [← hprU, hside, hsw, hwEq, hwu], ?_⟩
        rw [hbound' u hu.1 (C'.r w) (Nat.le_of_not_lt hfwd')]
        intro k hk1 hk2
        have hku : k ≤ b := by have := hrInB u hu.1 hBu.1 hBu.2; omega
        have hkw : a ≤ k := by have := hrInB w hw.1 hBw.1 hBw.2; omega
        obtain ⟨z, hz, hz1, hz2, hrz', hprz⟩ := hpr'Inside k hkw hku
        let j := C.r z - a
        have hj : j < m := by omega
        have hrzEq : C'.r z = a + compactRank (subC.r m) (subC.r j) := by
          rw [hrRead z hz, ite_eq_left ⟨hz1, hz2⟩]
        have hcr1 : compactRank (subC.r m) (subC.r t) ≤ compactRank (subC.r m) (subC.r j) := by
          rw [hrw', ← hrz', hrzEq] at hk1; omega
        have hcr2 : compactRank (subC.r m) (subC.r j) ≤ compactRank (subC.r m) (subC.r i) := by
          rw [hru', ← hrz', hrzEq] at hk2; omega
        have hsr1 : subC.r t ≤ subC.r j := by
          by_cases hlt : subC.r j < subC.r t
          · have := (compactRank_lt_iff (hsubNe j hj) (hsubNe t ht)).mpr hlt; omega
          · omega
        have hsr2 : subC.r j ≤ subC.r i := by
          by_cases hlt : subC.r i < subC.r j
          · have := (compactRank_lt_iff (hsubNe i hi) (hsubNe j hj)).mpr hlt; omega
          · omega
        have hsubLocI := hsubLoc i (by rw [hsubSz]; omega)
        have hsubLocJ := hsubLoc j (by rw [hsubSz]; omega)
        have hsubLb := (stack_spec (priorities subGame subC)).2 (subC.r i)
          (by rw [priorities_size]; exact hsubLocI.1)
        have hdomSub := (hsubLb.iff (Nat.le_trans hsr1 hsr2)).mp hlb (subC.r j) hsr1 hsr2
        rw [readPr hsubLocJ.1 hsubLocJ.2.1, readPr hsubLocI.1 hsubLocI.2.1] at hdomSub
        have hprJ : subGame.pr j = G'.pr (val (inverse G C) (a + j)) :=
          buildBracketSubGame_pr_lt G' C (inverse G C) p a b j hj
        have hzInv : val (inverse G C) (a + j) = z := by
          have : a + j = C.r z := by omega
          rw [this]; exact (hloc z hz).2.1
        rw [hprJ, hzInv, hG'.pr hz, hprU] at hdomSub
        rw [hprz]; exact hdomSub
  -- Now verify `checkParitySinglePerm G' C' = true`!
  refine ⟨check_iff.mpr ⟨hwf', hsized', ?_⟩, hwinEq, houtTouch⟩
  intro v hv'
  have hv : v < G.numVerts := hn ▸ hv'
  have hcutV : C'.w v = decide (evenCount G' C' ≤ C'.r v) := by
    rw [hwEq, hcutEq, (hloc v hv).2.2.1]
    by_cases hB : a ≤ C.r v ∧ C.r v ≤ b
    · have h1 := hrInB v hv hB.1 hB.2
      have hlo := hcb.lo_le; have hhi := hcb.hi_lt
      apply decide_eq_decide.mpr
      cases hp : p
      · simp only [regionHi, hp, Bool.false_eq_true, ↓reduceIte] at hhi; omega
      · simp only [regionLo, hp, ↓reduceIte] at hlo; omega
    · rw [(houtTouch v hv hB).1]
  by_cases hB : a ≤ C.r v ∧ C.r v ≤ b
  · -- Case 1: `v` is INSIDE bracket `[a, b]`!
    let i := C.r v - a
    have hi : i < m := by omega
    have hvi : val (inverse G C) (a + i) = v := by
      have : a + i = C.r v := by omega
      rw [this]; exact (hloc v hv).2.1
    have hvp : C.w v = p := hregionW v hv hB.1 hB.2
    have hsubOwn : subGame.own i = G'.own v := by
      rw [buildBracketSubGame_own_lt G' C (inverse G C) p a b i hi, hvi]
    have hsubLocI := hsubLoc i (by rw [hsubSz]; omega)
    have hsw : subC.w i = p := hallKeep i (by omega)
    have hsubEdge := hsubLocI.2.2.2.2
    rw [hsubOwn, hsw] at hsubEdge
    refine ⟨hn.symm ▸ hrLt v hv, hinv' v hv, hcutV, ?_, ?_⟩
    · -- `C'.move v < G'.numVerts`
      rw [hmvRead v hv, ite_eq_left hB]
      by_cases ho : G'.own v = p
      · rw [ite_eq_left (beq_iff_eq.mpr ho)]
        dsimp only
        rw [ite_eq_left ho] at hsubEdge
        change (if subC.move i < m then val (inverse G C) (a + subC.move i)
          else ((G'.adj v).find? fun w => C.w w == p && decide (b < C.r w)).getD 0) < G'.numVerts
        by_cases htm : subC.move i < m
        · rw [ite_eq_left htm]
          exact hn.symm ▸ (inverse_in_bounds hvalid (r := a + subC.move i) (by omega)).1
        · rw [ite_eq_right htm]
          have hex : ∃ w ∈ G'.adj v, C.w w = p ∧ b < C.r w := by
            have hadj := (buildBracketSubGame_adj_lt G' C (inverse G C) p a b i hi (subC.move i)).mp hsubEdge.1
            rcases hadj with ⟨hlt, _⟩ | ⟨_, hEx⟩
            · omega
            · simpa [hvi] using hEx
          cases hf : (G'.adj v).find? (fun w => C.w w == p && decide (b < C.r w)) with
          | none =>
            obtain ⟨w, hw, hwp, hbw⟩ := hex
            exact False.elim (List.find?_eq_none.mp hf w hw (by simp [hwp, hbw]))
          | some w =>
            exact ParityGame.closed hwf' hv' (List.mem_of_find?_eq_some hf)
      · rw [ite_eq_right (by rw [beq_false_of_ne ho]; decide)]
        exact hn.symm ▸ (hloc v hv).2.2.2.1
    · -- Transition check at `v ∈ B`
      rw [hwEq, hvp]
      by_cases ho : G'.own v = p
      · rw [ite_eq_left ho]
        rw [ite_eq_left ho] at hsubEdge
        rw [hmvRead v hv, ite_eq_left hB, ite_eq_left (beq_iff_eq.mpr ho)]
        dsimp only
        by_cases htm : subC.move i < m
        · have hmvEq : (if subC.move (C.r v - a) < m then val (inverse G C) (a + subC.move (C.r v - a))
              else ((G'.adj v).find? fun w => C.w w == p && decide (b < C.r w)).getD 0) =
              val (inverse G C) (a + subC.move i) := ite_eq_left htm
          rw [hmvEq]
          have hadj := (buildBracketSubGame_adj_lt G' C (inverse G C) p a b i hi (subC.move i)).mp hsubEdge.1
          rcases hadj with ⟨_, w, hw, ha1, hb1, hsubT⟩ | ⟨heq, _⟩
          · rw [hvi] at hw
            have hwlt : w < G.numVerts := hn ▸ ParityGame.closed hwf' hv' hw
            have hwinv : val (inverse G C) (a + subC.move i) = w := by
              rw [← hsubT, Nat.add_sub_of_le ha1]
              exact (hloc w hwlt).2.1
            refine ⟨hwinv.symm ▸ hw, ?_⟩
            simpa [hvi] using hlegalInside i (subC.move i) hi htm hsubEdge.2
          · omega
        · have hmvEq : (if subC.move (C.r v - a) < m then val (inverse G C) (a + subC.move (C.r v - a))
              else ((G'.adj v).find? fun w => C.w w == p && decide (b < C.r w)).getD 0) =
              ((G'.adj v).find? fun w => C.w w == p && decide (b < C.r w)).getD 0 := ite_eq_right htm
          rw [hmvEq]
          have hex : ∃ w ∈ G'.adj v, C.w w = p ∧ b < C.r w := by
            have hadj := (buildBracketSubGame_adj_lt G' C (inverse G C) p a b i hi (subC.move i)).mp hsubEdge.1
            rcases hadj with ⟨hlt, _⟩ | ⟨_, hEx⟩
            · omega
            · simpa [hvi] using hEx
          cases hf : (G'.adj v).find? (fun w => C.w w == p && decide (b < C.r w)) with
          | none =>
            obtain ⟨w, hw, hwp, hbw⟩ := hex
            exact False.elim (List.find?_eq_none.mp hf w hw (by simp [hwp, hbw]))
          | some w =>
            have hmem : w ∈ G'.adj v := List.mem_of_find?_eq_some hf
            have hpred := List.find?_some (p := fun w => C.w w == p && decide (b < C.r w)) hf
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
            have hwlt : w < G.numVerts := hn ▸ ParityGame.closed hwf' hv' hmem
            have hnotW : ¬ (a ≤ C.r w ∧ C.r w ≤ b) := by omega
            have hrwEq : C'.r w = C.r w := (houtTouch w hwlt hnotW).1
            have hrvB := hrInB v hv hB.1 hB.2
            simp only [Option.getD_some]
            refine ⟨hmem, ⟨by rw [hwEq, hwEq, hvp, hpred.1], Or.inl (by omega)⟩⟩
      · rw [ite_eq_right ho]
        rw [ite_eq_right ho] at hsubEdge
        intro w hw
        have hwlt : w < G.numVerts := hn ▸ ParityGame.closed hwf' hv' hw
        -- Show `C.w w = p ∧ a ≤ C.r w` (for both old edges in `G` and new edges in `ΔE`!).
        have hstayOfLegal : Legal G C (bounds G C) v w → C.w w = p ∧ a ≤ C.r w := by
          intro hlegG
          refine ⟨hlegG.1.trans hvp, ?_⟩
          by_cases hgt : regionLo G C p < a
          · rcases hlegG.2 with hfwd | ⟨_, hlb⟩
            · omega
            · have hlbV : LeftBound (priorities G C) (C.r v) (val (bounds G C) (C.r v)) :=
                (stack_spec (priorities G C)).2 (C.r v) (by rw [priorities_size]; exact (hloc v hv).1)
              have hnoL := hcb.no_left_exit hgt hB.1 hB.2 hlbV
              omega
          · have hww := (hloc w hwlt).2.2.1
            have hwp := hlegG.1.trans hvp
            rw [hwp] at hww
            have hlo := hcb.lo_le
            cases hp : p
            · simp only [regionLo, hp, Bool.false_eq_true, ↓reduceIte] at hgt hlo; omega
            · simp only [regionLo, hp, ↓reduceIte] at hgt hlo
              rw [hp] at hww
              have hcutW := of_decide_eq_true hww.symm; omega
        have hstay : C.w w = p ∧ a ≤ C.r w := by
          rcases ((hG'.adj_iff hv w).mp hw).2 with hold | hadd
          · have hmG := (hloc v hv).2.2.2.2
            have hoG : G.own v ≠ C.w v := by rw [← hG'.own hv, hvp]; exact ho
            rw [ite_eq_right hoG] at hmG
            exact hstayOfLegal (hmG w hold)
          · by_cases hfe : fastAcceptEdge G C (bounds G C) (v, w) = false
            · have hc := hcover (v, w) hadd hfe
              exact ⟨hregionW w hwlt hc.2.2.2.2.1 hc.2.2.2.2.2, hc.2.2.2.2.1⟩
            · have hfet : fastAcceptEdge G C (bounds G C) (v, w) = true := by
                cases h : fastAcceptEdge G C (bounds G C) (v, w)
                · exact absurd h hfe
                · rfl
              unfold fastAcceptEdge at hfet
              have hltb : (v < G.numVerts && w < G.numVerts) = true := by simp [hv, hwlt]
              have hoG : G.own v ≠ C.w v := by rw [← hG'.own hv, hvp]; exact ho
              have hob : (G.own v == C.w v) = false := beq_false_of_ne hoG
              simp only [hltb, ↓reduceIte, hob, Bool.false_eq_true, decide_eq_true_eq] at hfet
              exact hstayOfLegal hfet
        by_cases hwb : C.r w ≤ b
        · let t := C.r w - a
          have ht : t < m := by omega
          have hwt : val (inverse G C) (a + t) = w := by
            have : a + t = C.r w := by omega
            rw [this]; exact (hloc w hwlt).2.1
          have htAdj : t ∈ subGame.adj i :=
            (buildBracketSubGame_adj_lt G' C (inverse G C) p a b i hi t).mpr
              (Or.inl ⟨ht, w, hvi.symm ▸ hw, hstay.2, hwb, rfl⟩)
          simpa [hvi, hwt] using hlegalInside i t hi ht (hsubEdge t htAdj)
        · have hnotW : ¬ (a ≤ C.r w ∧ C.r w ≤ b) := by omega
          have hrwEq : C'.r w = C.r w := (houtTouch w hwlt hnotW).1
          have hrvB := hrInB v hv hB.1 hB.2
          exact ⟨by rw [hwEq, hwEq, hvp, hstay.1], Or.inl (by omega)⟩
  · -- Case 2: `v` is OUTSIDE bracket `[a, b]`!
    obtain ⟨hr, _, _, hmv, hedge⟩ := hloc v hv
    obtain ⟨hrvEq, hmvEq⟩ := houtTouch v hv hB
    refine ⟨hn.symm ▸ hrLt v hv, hinv' v hv, hcutV, by rw [hmvEq, hn]; exact hmv, ?_⟩
    rw [hG'.own hv, hwEq]
    split at hedge <;> rename_i ho
    · rw [ite_eq_left ho, hmvEq]
      refine ⟨(hG'.adj_iff hv (C.move v)).mpr ⟨hmv, Or.inl hedge.1⟩, ?_⟩
      exact hlegalOutside v (C.move v) hv hmv hB hedge.2
    · rw [ite_eq_right ho]
      intro w hw
      have hwlt : w < G.numVerts := hn ▸ ParityGame.closed hwf' hv' hw
      rcases ((hG'.adj_iff hv w).mp hw).2 with hold | hadd
      · exact hlegalOutside v w hv hwlt hB (hedge w hold)
      · have hfe : fastAcceptEdge G C (bounds G C) (v, w) = true := by
          cases h : fastAcceptEdge G C (bounds G C) (v, w)
          · exfalso
            have hc := hcover (v, w) hadd h
            exact hB ⟨hc.2.2.1, hc.2.2.2.1⟩
          · rfl
        unfold fastAcceptEdge at hfe
        have hltb : (v < G.numVerts && w < G.numVerts) = true := by simp [hv, hwlt]
        have hob : (G.own v == C.w v) = false := beq_false_of_ne ho
        simp only [hltb, ↓reduceIte, hob, Bool.false_eq_true, decide_eq_true_eq] at hfe
        exact hlegalOutside v w hv hwlt hB hfe

theorem spliceIntervalCertifying_sound (G : ParityGame) (C : SinglePermCert)
    (ΔE : List (Nat × Nat)) (p : Bool) (a b : Nat)
    (hvalid : checkParitySinglePerm G C = true)
    (hcb : ClosedBracket (priorities G C) (regionLo G C p) (regionHi G C p) a b)
    (hcover : ∀ e ∈ ΔE, fastAcceptEdge G C (bounds G C) e = false →
      e.1 < G.numVerts ∧ e.2 < G.numVerts ∧
      a ≤ C.r e.1 ∧ C.r e.1 ≤ b ∧ a ≤ C.r e.2 ∧ C.r e.2 ≤ b)
    {C' : SinglePermCert}
    (hsplice : spliceIntervalCertifying (addEdges G ΔE) C (inverse G C) p a b = some C') :
    checkParitySinglePerm (addEdges G ΔE) C' = true ∧
    C'.win = C.win ∧
    (∀ x, x < G.numVerts → ¬ (a ≤ C.r x ∧ C.r x ≤ b) → C'.r x = C.r x ∧ C'.move x = C.move x) :=
  spliceIntervalCertifying_extension_sound G (addEdges G ΔE) C ΔE p a b (addEdges_spec G ΔE)
    hvalid hcb hcover hsplice

/-! ### 1.4 Full Incremental Maintenance Algorithm (`updateParityIncremental`) -/

private def spanBadEdges (C : SinglePermCert) (p : Bool) :
    List (Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | (u, v) :: rest =>
    if C.w u == p && C.w v == p then
      let lo0 := Nat.min (C.r u) (C.r v)
      let hi0 := Nat.max (C.r u) (C.r v)
      match rest with
      | [] => some (lo0, hi0)
      | _ =>
        match spanBadEdges C p rest with
        | none => none
        | some (lo1, hi1) => some (Nat.min lo0 lo1, Nat.max hi0 hi1)
    else none

private theorem spanBadEdges_spec (C : SinglePermCert) (p : Bool) (es : List (Nat × Nat))
    {s t : Nat} (h : spanBadEdges C p es = some (s, t)) :
    es ≠ [] ∧ s ≤ t ∧
    (∀ e ∈ es, C.w e.1 = p ∧ C.w e.2 = p ∧ s ≤ C.r e.1 ∧ C.r e.1 ≤ t ∧ s ≤ C.r e.2 ∧ C.r e.2 ≤ t) ∧
    (∃ e ∈ es, (C.r e.1 = s ∨ C.r e.2 = s)) ∧
    (∃ e ∈ es, (C.r e.1 = t ∨ C.r e.2 = t)) := by
  induction es generalizing s t with
  | nil => simp [spanBadEdges] at h
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    unfold spanBadEdges at h
    split at h <;> rename_i hcond
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases rest with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hle1 : Nat.min (C.r u) (C.r v) ≤ C.r u := Nat.min_le_left _ _
        have hle2 : Nat.min (C.r u) (C.r v) ≤ C.r v := Nat.min_le_right _ _
        have hge1 : C.r u ≤ Nat.max (C.r u) (C.r v) := Nat.le_max_left _ _
        have hge2 : C.r v ≤ Nat.max (C.r u) (C.r v) := Nat.le_max_right _ _
        refine ⟨by simp, by omega, ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_singleton.mp hx]
          exact ⟨hcond.1, hcond.2, hle1, hge1, hle2, hge2⟩
        · refine ⟨(u, v), List.mem_cons_self, ?_⟩
          dsimp only
          by_cases hcmp : C.r u ≤ C.r v
          · exact Or.inl (Nat.min_eq_left hcmp).symm
          · exact Or.inr (Nat.min_eq_right (Nat.le_of_not_ge hcmp)).symm
        · refine ⟨(u, v), List.mem_cons_self, ?_⟩
          dsimp only
          by_cases hcmp : C.r u ≤ C.r v
          · exact Or.inr (Nat.max_eq_right hcmp).symm
          · exact Or.inl (Nat.max_eq_left (Nat.le_of_not_ge hcmp)).symm
      | cons e2 rest2 =>
        dsimp only at h
        cases hrec : spanBadEdges C p (e2 :: rest2) with
        | none => simp [hrec] at h
        | some p1 =>
          rcases p1 with ⟨lo1, hi1⟩
          simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨_, hst1, hall1, hexS1, hexT1⟩ := ih hrec
          have hmnL : Nat.min (Nat.min (C.r u) (C.r v)) lo1 ≤ Nat.min (C.r u) (C.r v) := Nat.min_le_left _ _
          have hmnR : Nat.min (Nat.min (C.r u) (C.r v)) lo1 ≤ lo1 := Nat.min_le_right _ _
          have hmxL : Nat.max (C.r u) (C.r v) ≤ Nat.max (Nat.max (C.r u) (C.r v)) hi1 := Nat.le_max_left _ _
          have hmxR : hi1 ≤ Nat.max (Nat.max (C.r u) (C.r v)) hi1 := Nat.le_max_right _ _
          have hle1 : Nat.min (C.r u) (C.r v) ≤ C.r u := Nat.min_le_left _ _
          have hle2 : Nat.min (C.r u) (C.r v) ≤ C.r v := Nat.min_le_right _ _
          have hge1 : C.r u ≤ Nat.max (C.r u) (C.r v) := Nat.le_max_left _ _
          have hge2 : C.r v ≤ Nat.max (C.r u) (C.r v) := Nat.le_max_right _ _
          refine ⟨by simp, by omega, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · dsimp only; exact ⟨hcond.1, hcond.2, by omega, by omega, by omega, by omega⟩
            · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall1 x hx'
              exact ⟨h1, h2, by omega, by omega, by omega, by omega⟩
          · by_cases hmin : Nat.min (C.r u) (C.r v) ≤ lo1
            · have heqMin : Nat.min (Nat.min (C.r u) (C.r v)) lo1 = Nat.min (C.r u) (C.r v) :=
                Nat.min_eq_left hmin
              refine ⟨(u, v), List.mem_cons_self, ?_⟩
              dsimp only; rw [heqMin]
              by_cases hcmp : C.r u ≤ C.r v
              · exact Or.inl (Nat.min_eq_left hcmp).symm
              · exact Or.inr (Nat.min_eq_right (Nat.le_of_not_ge hcmp)).symm
            · have heqMin : Nat.min (Nat.min (C.r u) (C.r v)) lo1 = lo1 :=
                Nat.min_eq_right (Nat.le_of_not_ge hmin)
              obtain ⟨x, hx, hxs⟩ := hexS1
              exact ⟨x, List.mem_cons_of_mem _ hx, by rw [heqMin]; exact hxs⟩
          · by_cases hmax : hi1 ≤ Nat.max (C.r u) (C.r v)
            · have heqMax : Nat.max (Nat.max (C.r u) (C.r v)) hi1 = Nat.max (C.r u) (C.r v) :=
                Nat.max_eq_left hmax
              refine ⟨(u, v), List.mem_cons_self, ?_⟩
              dsimp only; rw [heqMax]
              by_cases hcmp : C.r u ≤ C.r v
              · exact Or.inr (Nat.max_eq_right hcmp).symm
              · exact Or.inl (Nat.max_eq_left (Nat.le_of_not_ge hcmp)).symm
            · have heqMax : Nat.max (Nat.max (C.r u) (C.r v)) hi1 = hi1 :=
                Nat.max_eq_right (Nat.le_of_not_ge hmax)
              obtain ⟨x, hx, hxt⟩ := hexT1
              exact ⟨x, List.mem_cons_of_mem _ hx, by rw [heqMax]; exact hxt⟩
    · cases h

/-- Zero-rebuild three-tier incremental parity maintenance on a caller-supplied updated graph
`G'` (satisfying `AddedEdgesSpec G ΔE G'`) with precomputed `inv := inverse G C`,
`A := priorities G C`, and `L := bounds G C`:
1. **`O(|ΔE|)` Fast-Path**: if `fastAcceptAddedEdges` accepts `ΔE`, return `C` immediately!
2. **Localized Cartesian Bracket Splice**: if all failing edges lie in one winning region `p`,
   compute the minimal closed bracket `[a, b]` in `O(b - a)` via `expandBracket A` and call
   `spliceIntervalCertifying` on only `b - a + 2` vertices!
3. **Fallback**: if a failing edge crosses regions or a vertex in `[a, b]` flips winner,
   re-solve `G'` via `solveParityCertifying`. -/
def updateParityIncrementalOn (G G' : ParityGame) (C : SinglePermCert)
    (inv A L : Array Nat) (ΔE : List (Nat × Nat)) : SinglePermCert :=
  if fastAcceptAddedEdges G C L ΔE then C
  else
    let bad := ΔE.filter fun e => !(fastAcceptEdge G C L e)
    match bad with
    | [] => C
    | (u0, _) :: _ =>
      let p := C.w u0
      match spanBadEdges C p bad with
      | none => solveParityCertifying G'
      | some (s, t) =>
        let rLo := regionLo G C p
        let rHi := regionHi G C p
        if rLo ≤ s && s ≤ t && t < rHi && rHi ≤ A.size then
          let (a, b) := expandBracket A rLo rHi s t
          match spliceIntervalCertifying G' C inv p a b with
          | some C' => C'
          | none => solveParityCertifying G'
        else solveParityCertifying G'

/-- Convenience wrapper applying `updateParityIncrementalOn` to `addEdges G ΔE`. -/
def updateParityIncremental (G : ParityGame) (C : SinglePermCert)
    (inv L : Array Nat) (ΔE : List (Nat × Nat)) : SinglePermCert :=
  if fastAcceptAddedEdges G C L ΔE then C
  else
    let A := Array.ofFn fun i : Fin G.numVerts => G.pr (val inv i)
    updateParityIncrementalOn G (addEdges G ΔE) C inv A L ΔE

/-- **Full Soundness & Completeness of Zero-Rebuild Incremental Maintenance
(`updateParityIncrementalOn_complete`)**:
For every valid `(G, C)`, every edge batch `ΔE`, and every updated graph `G'` satisfying
`AddedEdgesSpec G ΔE G'`, `updateParityIncrementalOn` returns an accepted `SinglePermCert`. -/
theorem updateParityIncrementalOn_complete (G G' : ParityGame) (C : SinglePermCert)
    (ΔE : List (Nat × Nat))
    (hG' : AddedEdgesSpec G ΔE G')
    (hvalid : checkParitySinglePerm G C = true) :
    checkParitySinglePerm G'
      (updateParityIncrementalOn G G' C (inverse G C) (priorities G C) (bounds G C) ΔE) = true := by
  unfold updateParityIncrementalOn
  by_cases hfast : fastAcceptAddedEdges G C (bounds G C) ΔE = true
  · rw [ite_eq_left hfast]
    have hwf := (check_iff.mp hvalid).1
    exact fastAccept_extension_sound G G' C ΔE hvalid hG'.wf hG'.numVerts
      (fun _ hv => hG'.own hv) (fun _ hv => hG'.pr hv)
      (fun v hv w hw => (hG'.adj_iff hv w).mpr ⟨ParityGame.closed hwf hv hw, Or.inl hw⟩)
      (fun v hv w hw => ((hG'.adj_iff hv w).mp hw).2) hfast
  · rw [ite_eq_right hfast]
    dsimp only
    generalize hbad : ΔE.filter (fun e => !(fastAcceptEdge G C (bounds G C) e)) = bad
    cases bad with
    | nil =>
      exfalso
      apply hfast
      apply (fastAcceptAddedEdges_iff G C (bounds G C) ΔE).mpr
      intro e he
      have hnot := List.filter_eq_nil_iff.mp hbad e he
      cases hfe : fastAcceptEdge G C (bounds G C) e
      · rw [hfe] at hnot; exact absurd rfl hnot
      · rfl
    | cons e0 rest =>
      rcases e0 with ⟨u0, v0⟩
      dsimp only
      generalize hspan : spanBadEdges C (C.w u0) ((u0, v0) :: rest) = sp
      cases sp with
      | none => exact solveParityCertifying_complete hG'.wf
      | some st =>
        rcases st with ⟨s, t⟩
        dsimp only
        by_cases hguard : (regionLo G C (C.w u0) ≤ s && s ≤ t && t < regionHi G C (C.w u0) &&
            regionHi G C (C.w u0) ≤ (priorities G C).size) = true
        · have hguard' : regionLo G C (C.w u0) ≤ s ∧ s ≤ t ∧ t < regionHi G C (C.w u0) ∧
              regionHi G C (C.w u0) ≤ (priorities G C).size := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
            exact ⟨hguard.1.1.1, hguard.1.1.2, hguard.1.2, hguard.2⟩
          rw [ite_eq_left hguard]
          have hexp := expandBracket_spec (priorities G C) hguard'.1 hguard'.2.1 hguard'.2.2.1 hguard'.2.2.2
          have hsp := spanBadEdges_spec C (C.w u0) ((u0, v0) :: rest) hspan
          have hcover : ∀ e ∈ ΔE, fastAcceptEdge G C (bounds G C) e = false →
              e.1 < G.numVerts ∧ e.2 < G.numVerts ∧
              (expandBracket (priorities G C) (regionLo G C (C.w u0)) (regionHi G C (C.w u0)) s t).1 ≤ C.r e.1 ∧
              C.r e.1 ≤ (expandBracket (priorities G C) (regionLo G C (C.w u0)) (regionHi G C (C.w u0)) s t).2 ∧
              (expandBracket (priorities G C) (regionLo G C (C.w u0)) (regionHi G C (C.w u0)) s t).1 ≤ C.r e.2 ∧
              C.r e.2 ≤ (expandBracket (priorities G C) (regionLo G C (C.w u0)) (regionHi G C (C.w u0)) s t).2 := by
            intro e he hfe
            have hlt : e.1 < G.numVerts ∧ e.2 < G.numVerts := by
              unfold fastAcceptEdge at hfe
              by_cases h1 : e.1 < G.numVerts ∧ e.2 < G.numVerts
              · exact h1
              · have : (e.1 < G.numVerts && e.2 < G.numVerts) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                simp [this] at hfe
            have hmemBad : e ∈ (u0, v0) :: rest := by
              rw [← hbad]; exact List.mem_filter.mpr ⟨he, by simp [hfe]⟩
            obtain ⟨_, _, h1, h2, h3, h4⟩ := hsp.2.2.1 e hmemBad
            exact ⟨hlt.1, hlt.2, by omega, by omega, by omega, by omega⟩
          cases hspl : spliceIntervalCertifying G' C (inverse G C) (C.w u0)
              (expandBracket (priorities G C) (regionLo G C (C.w u0)) (regionHi G C (C.w u0)) s t).1
              (expandBracket (priorities G C) (regionLo G C (C.w u0)) (regionHi G C (C.w u0)) s t).2 with
          | none => exact solveParityCertifying_complete hG'.wf
          | some C' =>
            exact (spliceIntervalCertifying_extension_sound G G' C ΔE (C.w u0) _ _ hG' hvalid hexp.1 hcover hspl).1
        · rw [ite_eq_right hguard]
          exact solveParityCertifying_complete hG'.wf

/-- **Full Soundness & Completeness of Incremental Parity Maintenance
(`updateParityIncremental_complete`)**:
For every valid `(G, C)` and every edge batch `ΔE`, `updateParityIncremental` always returns
an accepted `SinglePermCert` for `addEdges G ΔE`. -/
theorem updateParityIncremental_complete (G : ParityGame) (C : SinglePermCert)
    (ΔE : List (Nat × Nat))
    (hvalid : checkParitySinglePerm G C = true) :
    checkParitySinglePerm (addEdges G ΔE)
      (updateParityIncremental G C (inverse G C) (bounds G C) ΔE) = true := by
  unfold updateParityIncremental
  by_cases hfast : fastAcceptAddedEdges G C (bounds G C) ΔE = true
  · rw [ite_eq_left hfast]
    exact fastAcceptAddedEdges_sound G C ΔE hvalid hfast
  · rw [ite_eq_right hfast]
    exact updateParityIncrementalOn_complete G (addEdges G ΔE) C ΔE (addEdges_spec G ΔE) hvalid

/-- Type-safe bundle pairing a validated `SinglePermCert` with its canonical precomputed
auxiliary arrays (`inv = inverse G cert`, `prios = priorities G cert`,
`leftBounds = bounds G cert`), ruling out mismatched-array API traps at compile time. -/
structure IndexedParityCert (G : ParityGame) where
  cert : SinglePermCert
  inv : Array Nat
  prios : Array Nat
  leftBounds : Array Nat
  inv_eq : inv = inverse G cert
  prios_eq : prios = priorities G cert
  leftBounds_eq : leftBounds = bounds G cert
  valid : checkParitySinglePerm G cert = true

def IndexedParityCert.ofValid {G : ParityGame} (C : SinglePermCert)
    (hvalid : checkParitySinglePerm G C = true) : IndexedParityCert G where
  cert := C
  inv := inverse G C
  prios := priorities G C
  leftBounds := bounds G C
  inv_eq := rfl
  prios_eq := rfl
  leftBounds_eq := rfl
  valid := hvalid

def updateIndexedIncremental {G : ParityGame} (idx : IndexedParityCert G)
    (G' : ParityGame) (ΔE : List (Nat × Nat)) : SinglePermCert :=
  updateParityIncrementalOn G G' idx.cert idx.inv idx.prios idx.leftBounds ΔE

theorem updateIndexedIncremental_complete {G G' : ParityGame} (idx : IndexedParityCert G)
    (ΔE : List (Nat × Nat)) (hG' : AddedEdgesSpec G ΔE G') :
    checkParitySinglePerm G' (updateIndexedIncremental idx G' ΔE) = true := by
  unfold updateIndexedIncremental
  rw [idx.inv_eq, idx.prios_eq, idx.leftBounds_eq]
  exact updateParityIncrementalOn_complete G G' idx.cert ΔE hG' idx.valid

/-! ## Part 2: Compositional `OpenFix` Module-Template Summarization & `O(n)` Chain Pasting -/

/-! ### 2.1 Direct Certifying Zielonka Solver for Open Parity Modules (`solveOpenModule`) -/

/-- Canonical duplicate-free enumeration of all nodes in `Node I O k`. -/
def allNodes (I O : PortSig) (k : Nat) : List (Node I O k) :=
  (List.finRange I.n).map Node.inp ++
  (List.finRange k).map Node.mid ++
  (List.finRange O.n).map Node.out

theorem mem_allNodes {I O : PortSig} {k : Nat} (u : Node I O k) : u ∈ allNodes I O k := by
  unfold allNodes
  cases u with
  | inp i =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  | mid x =>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩))
  | out o =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨o, List.mem_finRange o, rfl⟩)

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
    intro hm
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    exact hx (hinj y x heq ▸ hy)

theorem allNodes_nodup (I O : PortSig) (k : Nat) : (allNodes I O k).Nodup := by
  unfold allNodes
  have h1 : ((List.finRange I.n).map (@Node.inp I O k)).Nodup :=
    nodup_map_inj (fun _ _ h => Node.inp.inj h) (List.nodup_finRange I.n)
  have h2 : ((List.finRange k).map (@Node.mid I O k)).Nodup :=
    nodup_map_inj (fun _ _ h => Node.mid.inj h) (List.nodup_finRange k)
  have h3 : ((List.finRange O.n).map (@Node.out I O k)).Nodup :=
    nodup_map_inj (fun _ _ h => Node.out.inj h) (List.nodup_finRange O.n)
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h1, h2, ?_⟩, h3, ?_⟩
  · intro a ha b hb heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    cases heq
  · intro a ha b hb heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha1 | ha2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha1; cases heq
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha2; cases heq

theorem allNodes_length (I O : PortSig) (k : Nat) :
    (allNodes I O k).length = I.n + k + O.n := by
  simp [allNodes, Nat.add_assoc]

/-- List-based interval progress condition matching `OpenFixDoubleCat.IntervalStep`. -/
private abbrev OpenStep {I O : PortSig} (M : OpenParitySys I O) (W : List (Node I O M.k))
    (rank : Node I O M.k → Nat) (u v : Node I O M.k) : Prop :=
  rank v < rank u ∨
  (rank u ≤ rank v ∧ M.prio v % 2 = 0 ∧
    ∀ w ∈ W, rank u ≤ rank w → rank w ≤ rank v → M.prio w ≤ M.prio v)

/-- Certified Even dominion inside sub-game node list `S`. -/
private structure OpenDom {I O : PortSig} (M : OpenParitySys I O)
    (S W : List (Node I O M.k))
    (σ : Node I O M.k → Node I O M.k) (rank : Node I O M.k → Nat) (bound : Nat) : Prop where
  nd : W.Nodup
  sub : W ⊆ S
  bounded : ∀ u ∈ W, rank u < bound
  even_move : ∀ u ∈ W, u.isExit = false → M.owner u = false →
    M.edge u (σ u) = true ∧ σ u ∈ W ∧ OpenStep M W rank u (σ u)
  odd_closed : ∀ u ∈ W, u.isExit = false → M.owner u = true →
    ∀ v ∈ S, M.edge u v = true → v ∈ W ∧ OpenStep M W rank u v

private abbrev DomCert {I O : PortSig} (M : OpenParitySys I O) (S : List (Node I O M.k)) :=
  { d : List (Node I O M.k) × (Node I O M.k → Node I O M.k) × (Node I O M.k → Nat) × Nat //
    OpenDom M S d.1 d.2.1 d.2.2.1 d.2.2.2 }

private def listDiff {α : Type} [DecidableEq α] (S B : List α) : List α :=
  S.filter fun u => decide (u ∉ B)

private theorem mem_listDiff {α : Type} [DecidableEq α] {S B : List α} {u : α} :
    u ∈ listDiff S B ↔ u ∈ S ∧ u ∉ B := by
  simp [listDiff]

private theorem listDiff_shorter {α : Type} [DecidableEq α] {S B : List α}
    (nd : S.Nodup) (sub : B ⊆ S) (ne : B ≠ []) : (listDiff S B).length < S.length := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil B ne
  have hnd : (x :: listDiff S B).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (mem_listDiff.mp h).2 hx, nd.filter _⟩
  exact hnd.length_le_of_subset fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact sub hx
    · exact (mem_listDiff.mp hy').1

/-- Predicate: non-exit vertex `u ∈ S \ B` is attracted in 1 step by Even into `B`. -/
private def evenDraws {I O : PortSig} (M : OpenParitySys I O) (S B : List (Node I O M.k))
    (u : Node I O M.k) : Bool :=
  decide (u ∉ B ∧ u.isExit = false ∧
    if M.owner u = false then ∃ v ∈ B, M.edge u v = true
    else ∀ v ∈ S, M.edge u v = true → v ∈ B)

private theorem evenAttr_stop {I O : PortSig} {M : OpenParitySys I O}
    {S B : List (Node I O M.k)} (hfind : S.find? (evenDraws M S B) = none) :
    ∀ u ∈ listDiff S B, u.isExit = false → M.owner u = false → ∀ v ∈ B, M.edge u v = false := by
  intro u hu hne ho v hv
  cases he : M.edge u v
  · rfl
  · exfalso
    obtain ⟨huS, huB⟩ := mem_listDiff.mp hu
    have hnone := List.find?_eq_none.mp hfind u huS
    have htrue : evenDraws M S B u = true := by
      unfold evenDraws; apply decide_eq_true
      exact ⟨huB, hne, by rw [ite_eq_left ho]; exact ⟨v, hv, he⟩⟩
    exact hnone htrue

private theorem evenAttr_step_dom {I O : PortSig} {M : OpenParitySys I O}
    {S B : List (Node I O M.k)} {σ : Node I O M.k → Node I O M.k}
    {rank : Node I O M.k → Nat} {bound : Nat} {x : Node I O M.k}
    (hdom : OpenDom M S B σ rank bound)
    (hfind : S.find? (evenDraws M S B) = some x) :
    let target : Node I O M.k :=
      if M.owner x = false then (B.find? fun v => M.edge x v).getD x else x
    OpenDom M S (x :: B) (fun u => if u = x then target else σ u)
      (fun u => if u = x then bound else rank u) (bound + 1) := by
  have hxS : x ∈ S := List.mem_of_find?_eq_some hfind
  have hxProps := of_decide_eq_true (List.find?_some (p := evenDraws M S B) hfind)
  obtain ⟨hxNotB, _, hxForce⟩ := hxProps
  have hnd' : (x :: B).Nodup := List.nodup_cons.mpr ⟨hxNotB, hdom.nd⟩
  have hsub' : x :: B ⊆ S := List.cons_subset.mpr ⟨hxS, hdom.sub⟩
  let target : Node I O M.k :=
    if M.owner x = false then (B.find? fun v => M.edge x v).getD x else x
  let σ' : Node I O M.k → Node I O M.k := fun u => if u = x then target else σ u
  let rank' : Node I O M.k → Nat := fun u => if u = x then bound else rank u
  change OpenDom M S (x :: B) σ' rank' (bound + 1)
  have hstepLift : ∀ u v, u ∈ B → v ∈ B → OpenStep M B rank u v → OpenStep M (x :: B) rank' u v := by
    intro u v hu hv hst
    have hux : u ≠ x := fun h => hxNotB (h ▸ hu)
    have hvx : v ≠ x := fun h => hxNotB (h ▸ hv)
    unfold OpenStep
    simp only [rank', hux, hvx, ↓reduceIte]
    rcases hst with hlt | ⟨hle, hev, hmax⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨hle, hev, fun w hw hw1 hw2 => ?_⟩
      rcases List.mem_cons.mp hw with hwx | hwB
      · subst w
        simp only [↓reduceIte] at hw2
        have := hdom.bounded v hv; omega
      · have hwx : w ≠ x := fun h => hxNotB (h ▸ hwB)
        simp only [hwx, ↓reduceIte] at hw1 hw2
        exact hmax w hwB hw1 hw2
  refine ⟨hnd', hsub', ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with hux | huB
    · subst u; simp [rank']
    · have hux : u ≠ x := fun h => hxNotB (h ▸ huB)
      simp only [rank', hux, ↓reduceIte]
      have := hdom.bounded u huB; omega
  · intro u hu hne ho
    rcases List.mem_cons.mp hu with hux | huB
    · subst u
      rw [ite_eq_left ho] at hxForce
      obtain ⟨v0, hv0B, he0⟩ := hxForce
      cases hfb : B.find? (fun v => M.edge x v) with
      | none => exact False.elim (List.find?_eq_none.mp hfb v0 hv0B he0)
      | some v =>
        have hvB : v ∈ B := List.mem_of_find?_eq_some hfb
        have hvE : M.edge x v = true := List.find?_some (p := fun y => M.edge x y) hfb
        have hvx : v ≠ x := fun h => hxNotB (h ▸ hvB)
        have hσx : σ' x = v := by simp [σ', target, ho, hfb]
        rw [hσx]
        refine ⟨hvE, List.mem_cons_of_mem x hvB, Or.inl ?_⟩
        simp only [rank', ↓reduceIte, hvx]
        exact hdom.bounded v hvB
    · have hux : u ≠ x := fun h => hxNotB (h ▸ huB)
      obtain ⟨he, hσB, hst⟩ := hdom.even_move u huB hne ho
      have hσu : σ' u = σ u := by simp [σ', hux]
      rw [hσu]
      exact ⟨he, List.mem_cons_of_mem x hσB, hstepLift u (σ u) huB hσB hst⟩
  · intro u hu hne ho v hvS hvE
    rcases List.mem_cons.mp hu with hux | huB
    · subst u
      have hno : M.owner x ≠ false := by rw [ho]; decide
      rw [ite_eq_right hno] at hxForce
      have hvB : v ∈ B := hxForce v hvS hvE
      have hvx : v ≠ x := fun h => hxNotB (h ▸ hvB)
      refine ⟨List.mem_cons_of_mem x hvB, Or.inl ?_⟩
      simp only [rank', ↓reduceIte, hvx]
      exact hdom.bounded v hvB
    · obtain ⟨hvB, hst⟩ := hdom.odd_closed u huB hne ho v hvS hvE
      exact ⟨List.mem_cons_of_mem x hvB, hstepLift u v huB hvB hst⟩

/-- Grow an Even dominion `B` by adding 1-step Even-attracted non-exit vertices at strictly
increasing ranks `bound, bound + 1, ...`, so every added vertex strictly descends into `B`. -/
private def evenAttrDom {I O : PortSig} (M : OpenParitySys I O) (S : List (Node I O M.k))
    (ndS : S.Nodup) :
    (fuel : Nat) →
    (B : List (Node I O M.k)) → (σ : Node I O M.k → Node I O M.k) →
    (rank : Node I O M.k → Nat) → (bound : Nat) →
    OpenDom M S B σ rank bound → S.length ≤ B.length + fuel →
    { r : List (Node I O M.k) × (Node I O M.k → Node I O M.k) × (Node I O M.k → Nat) × Nat //
      OpenDom M S r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
      B ⊆ r.1 ∧
      (∀ u ∈ r.1, u ∉ B → u.isExit = false) ∧
      (∀ u ∈ listDiff S r.1, u.isExit = false → M.owner u = false → ∀ v ∈ r.1, M.edge u v = false) }
  | 0, B, σ, rank, bound, hdom, hf => by
    match hfind : S.find? (evenDraws M S B) with
    | none =>
      exact ⟨(B, σ, rank, bound), hdom, fun _ h => h, fun _ h1 h2 => absurd h1 h2, evenAttr_stop hfind⟩
    | some x =>
      have hxS : x ∈ S := List.mem_of_find?_eq_some hfind
      have hxNotB : x ∉ B := (of_decide_eq_true (List.find?_some (p := evenDraws M S B) hfind)).1
      have hlen := (List.nodup_cons.mpr ⟨hxNotB, hdom.nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hxS, hdom.sub⟩)
      exact False.elim (by simp only [List.length_cons] at hlen; omega)
  | f + 1, B, σ, rank, bound, hdom, hf => by
    match hfind : S.find? (evenDraws M S B) with
    | none =>
      exact ⟨(B, σ, rank, bound), hdom, fun _ h => h, fun _ h1 h2 => absurd h1 h2, evenAttr_stop hfind⟩
    | some x =>
      have hxNe : x.isExit = false := (of_decide_eq_true (List.find?_some (p := evenDraws M S B) hfind)).2.1
      let target : Node I O M.k :=
        if M.owner x = false then (B.find? fun v => M.edge x v).getD x else x
      let res := evenAttrDom M S ndS f (x :: B)
        (fun u => if u = x then target else σ u)
        (fun u => if u = x then bound else rank u)
        (bound + 1) (evenAttr_step_dom hdom hfind) (by simp only [List.length_cons]; omega)
      refine ⟨res.val, res.property.1, fun u hu => res.property.2.1 (List.mem_cons_of_mem x hu), ?_, res.property.2.2.2⟩
      intro u hu hnotB
      by_cases hux : u = x
      · subst u; exact hxNe
      · exact res.property.2.2.1 u hu (by simp [hux, hnotB])

/-! #### Dual Odd-Region Certificate & Two-Sided Exactness (`OddOpenParityCert`, `BothSidedOpenCert`) -/

/-- Dual port signature: flips ownership (`Even ↔ Odd`) and shifts priorities by `+ 1`
(preserving priority order `≤` while swapping even/odd parity). -/
def dualPort (P : PortSig) : PortSig where
  n := P.n
  prio := fun i => P.prio i + 1
  owner := fun i => !(P.owner i)

/-- Bijection between nodes of `M` and nodes of `dualOpenSys M`. -/
def dualNode {I O : PortSig} {k : Nat} : Node I O k → Node (dualPort I) (dualPort O) k
  | .inp i => .inp i
  | .mid x => .mid x
  | .out o => .out o

def undualNode {I O : PortSig} {k : Nat} : Node (dualPort I) (dualPort O) k → Node I O k
  | .inp i => .inp i
  | .mid x => .mid x
  | .out o => .out o

private theorem undual_dual {I O : PortSig} {k : Nat} (u : Node I O k) :
    undualNode (dualNode u) = u := by cases u <;> rfl

private theorem dual_undual {I O : PortSig} {k : Nat} (u : Node (dualPort I) (dualPort O) k) :
    dualNode (undualNode u) = u := by cases u <;> rfl

private theorem dualNode_isExit {I O : PortSig} {k : Nat} (u : Node I O k) :
    (dualNode u).isExit = u.isExit := by cases u <;> rfl

/-- Dual open parity system: turns Odd's winning region (`W = false`) into Even's winning
region (`!W = true`), preserving graph structure, `FeedForward`, and `hcomp`. -/
def dualOpenSys {I O : PortSig} (M : OpenParitySys I O) :
    OpenParitySys (dualPort I) (dualPort O) where
  k := M.k
  intPrio := fun x => M.intPrio x + 1
  intOwner := fun x => !(M.intOwner x)
  edge := fun u v => M.edge (undualNode u) (undualNode v)

private theorem dualOpenSys_prio {I O : PortSig} (M : OpenParitySys I O)
    (u : Node (dualPort I) (dualPort O) (dualOpenSys M).k) :
    (dualOpenSys M).prio u = M.prio (undualNode u) + 1 := by
  cases u <;> rfl

private theorem dualOpenSys_owner {I O : PortSig} (M : OpenParitySys I O)
    (u : Node (dualPort I) (dualPort O) (dualOpenSys M).k) :
    (dualOpenSys M).owner u = !(M.owner (undualNode u)) := by
  cases u <;> rfl

/-- Odd-side interval progress condition on the `W = false` region (exact dual of
`OpenFixDoubleCat.IntervalStep`). -/
def OddIntervalStep {I O : PortSig} (M : OpenParitySys I O)
    (W : Node I O M.k → Bool) (rankO : Node I O M.k → Nat)
    (u v : Node I O M.k) : Prop :=
  rankO v < rankO u ∨
  (rankO u ≤ rankO v ∧ M.prio v % 2 = 1 ∧
   ∀ w, W w = false → rankO u ≤ rankO w → rankO w ≤ rankO v → M.prio w ≤ M.prio v)

/-- Certified Odd dominion on the complement region `W = false` of `M : OpenParitySys I O`:
prevents any trivial/under-approximating `W := false` stub from passing module certification. -/
structure OddOpenParityCert {I O : PortSig} (M : OpenParitySys I O)
    (W : Node I O M.k → Bool) (σO : Node I O M.k → Node I O M.k)
    (rankO : Node I O M.k → Nat) : Prop where
  odd_move : ∀ u, W u = false → u.isExit = false → M.owner u = true →
    M.edge u (σO u) = true ∧ W (σO u) = false
  even_closed : ∀ u v, W u = false → u.isExit = false → M.owner u = false →
    M.edge u v = true → W v = false
  odd_progress : ∀ u, W u = false → u.isExit = false → M.owner u = true →
    OddIntervalStep M W rankO u (σO u)
  even_progress : ∀ u v, W u = false → u.isExit = false → M.owner u = false →
    M.edge u v = true → OddIntervalStep M W rankO u v

/-- Full two-sided exact partition certificate: `W = true` is certified Even-winning via
`OpenParityCert` AND `W = false` is simultaneously certified Odd-winning via `OddOpenParityCert`. -/
def BothSidedOpenCert {I O : PortSig} (M : OpenParitySys I O)
    (W : Node I O M.k → Bool)
    (σE : Node I O M.k → Node I O M.k) (rankE : Node I O M.k → Nat)
    (σO : Node I O M.k → Node I O M.k) (rankO : Node I O M.k → Nat) : Prop :=
  OpenParityCert M W σE rankE ∧ OddOpenParityCert M W σO rankO

/-- Transport `OddOpenParityCert` to `OpenParityCert (dualOpenSys M)`. -/
theorem OddOpenParityCert.toDual {I O : PortSig} {M : OpenParitySys I O}
    {W : Node I O M.k → Bool} {σO : Node I O M.k → Node I O M.k} {rankO : Node I O M.k → Nat}
    (c : OddOpenParityCert M W σO rankO) :
    OpenParityCert (dualOpenSys M)
      (fun u => !(W (undualNode u)))
      (fun u => dualNode (σO (undualNode u)))
      (fun u => rankO (undualNode u)) := by
  have hstep : ∀ (u v : Node (dualPort I) (dualPort O) (dualOpenSys M).k),
      OddIntervalStep M W rankO (undualNode u) (undualNode v) →
      IntervalStep (dualOpenSys M) (fun z => !(W (undualNode z))) (fun z => rankO (undualNode z)) u v := by
    intro u v h
    rcases h with hlt | ⟨hle, hodd, hmx⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨hle, by rw [dualOpenSys_prio]; omega, fun w hw h1 h2 => ?_⟩
      rw [dualOpenSys_prio, dualOpenSys_prio]
      have hwf : W (undualNode w) = false := by cases h : W (undualNode w) <;> simp_all
      have := hmx (undualNode w) hwf h1 h2
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hw hne ho
    have hwf : W (undualNode u) = false := by cases h : W (undualNode u) <;> simp_all
    have hne' : (undualNode u).isExit = false := by rw [← dualNode_isExit, dual_undual]; exact hne
    have ho' : M.owner (undualNode u) = true := by
      rw [dualOpenSys_owner] at ho; cases h : M.owner (undualNode u) <;> simp_all
    obtain ⟨he, hw'⟩ := c.odd_move (undualNode u) hwf hne' ho'
    refine ⟨?_, ?_⟩
    · change M.edge (undualNode u) (undualNode (dualNode (σO (undualNode u)))) = true
      rw [undual_dual]; exact he
    · change !(W (undualNode (dualNode (σO (undualNode u))))) = true
      rw [undual_dual, hw']; rfl
  · intro u v hw hne ho he
    have hwf : W (undualNode u) = false := by cases h : W (undualNode u) <;> simp_all
    have hne' : (undualNode u).isExit = false := by rw [← dualNode_isExit, dual_undual]; exact hne
    have ho' : M.owner (undualNode u) = false := by
      rw [dualOpenSys_owner] at ho; cases h : M.owner (undualNode u) <;> simp_all
    have hv := c.even_closed (undualNode u) (undualNode v) hwf hne' ho' he
    simp [hv]
  · intro u hw hne ho
    have hwf : W (undualNode u) = false := by cases h : W (undualNode u) <;> simp_all
    have hne' : (undualNode u).isExit = false := by rw [← dualNode_isExit, dual_undual]; exact hne
    have ho' : M.owner (undualNode u) = true := by
      rw [dualOpenSys_owner] at ho; cases h : M.owner (undualNode u) <;> simp_all
    have hs := c.odd_progress (undualNode u) hwf hne' ho'
    have hEq : undualNode (dualNode (σO (undualNode u))) = σO (undualNode u) := undual_dual _
    exact hstep u (dualNode (σO (undualNode u))) (hEq.symm ▸ hs)
  · intro u v hw hne ho he
    have hwf : W (undualNode u) = false := by cases h : W (undualNode u) <;> simp_all
    have hne' : (undualNode u).isExit = false := by rw [← dualNode_isExit, dual_undual]; exact hne
    have ho' : M.owner (undualNode u) = false := by
      rw [dualOpenSys_owner] at ho; cases h : M.owner (undualNode u) <;> simp_all
    exact hstep u v (c.even_progress (undualNode u) (undualNode v) hwf hne' ho' he)

private theorem embedLeft_dualNode {I K O : PortSig} {k₁ k₂ : Nat} (u : Node I K k₁) :
    embedLeft (O := dualPort O) (k₂ := k₂) (dualNode u) = dualNode (embedLeft u) := by
  cases u <;> rfl

private theorem embedRight_dualNode {I K O : PortSig} {k₁ k₂ : Nat} (u : Node K O k₂) :
    embedRight (I := dualPort I) (k₁ := k₁) (dualNode u) = dualNode (embedRight u) := by
  cases u <;> rfl

private theorem dual_hcomp_prio {I K O : PortSig} (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O)
    (u : Node I O (M₁.k + K.n + M₂.k)) :
    (hcomp (dualOpenSys M₁) (dualOpenSys M₂)).prio (dualNode u) = (hcomp M₁ M₂).prio u + 1 := by
  cases u with
  | inp i => rfl
  | out o => rfl
  | mid x =>
    simp only [dualNode, hcomp, OpenParitySys.prio, dualOpenSys, dualPort]
    by_cases h₁ : (x : Nat) < M₁.k
    · simp [h₁]
    · by_cases h₂ : (x : Nat) < M₁.k + K.n <;> simp [h₁, h₂]

private theorem dual_hcomp_owner {I K O : PortSig} (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O)
    (u : Node I O (M₁.k + K.n + M₂.k)) :
    (hcomp (dualOpenSys M₁) (dualOpenSys M₂)).owner (dualNode u) = !((hcomp M₁ M₂).owner u) := by
  cases u with
  | inp i => rfl
  | out o => rfl
  | mid x =>
    simp only [dualNode, hcomp, OpenParitySys.owner, dualOpenSys, dualPort]
    by_cases h₁ : (x : Nat) < M₁.k
    · simp [h₁]
    · by_cases h₂ : (x : Nat) < M₁.k + K.n <;> simp [h₁, h₂]

private theorem dual_hcomp_edge_iff {I K O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O)
    (u v : Node I O (M₁.k + K.n + M₂.k)) :
    (hcomp (dualOpenSys M₁) (dualOpenSys M₂)).edge (dualNode u) (dualNode v) = true ↔
    (hcomp M₁ M₂).edge u v = true := by
  rw [hcomp_edge_iff, hcomp_edge_iff]
  constructor
  · rintro (⟨u₁, v₁, hu, hv, he⟩ | ⟨u₂, v₂, hu, hv, he⟩)
    · refine Or.inl ⟨undualNode u₁, undualNode v₁, ?_, ?_, he⟩
      · cases u <;> cases u₁ <;> simp_all [dualNode, undualNode, embedLeft, dualOpenSys, dualPort, Fin.ext_iff]
        injection hu with h; exact congrArg Node.inp h
      · cases v <;> cases v₁ <;> simp_all [dualNode, undualNode, embedLeft, dualOpenSys, dualPort, Fin.ext_iff]
        injection hv with h; exact congrArg Node.inp h
    · refine Or.inr ⟨undualNode u₂, undualNode v₂, ?_, ?_, he⟩
      · cases u <;> cases u₂ <;> simp_all [dualNode, undualNode, embedRight, dualOpenSys, dualPort, Fin.ext_iff]
        injection hu with h; exact congrArg Node.out h
      · cases v <;> cases v₂ <;> simp_all [dualNode, undualNode, embedRight, dualOpenSys, dualPort, Fin.ext_iff]
        injection hv with h; exact congrArg Node.out h
  · rintro (⟨u₁, v₁, rfl, rfl, he⟩ | ⟨u₂, v₂, rfl, rfl, he⟩)
    · refine Or.inl ⟨dualNode u₁, dualNode v₁, (embedLeft_dualNode u₁).symm, (embedLeft_dualNode v₁).symm, ?_⟩
      change M₁.edge (undualNode (dualNode u₁)) (undualNode (dualNode v₁)) = true
      rw [undual_dual, undual_dual]; exact he
    · refine Or.inr ⟨dualNode u₂, dualNode v₂, (embedRight_dualNode u₂).symm, (embedRight_dualNode v₂).symm, ?_⟩
      change M₂.edge (undualNode (dualNode u₂)) (undualNode (dualNode v₂)) = true
      rw [undual_dual, undual_dual]; exact he

private theorem pastedRegion_dual {I K O : PortSig} {k₁ k₂ : Nat}
    (W₁ : Node I K k₁ → Bool) (W₂ : Node K O k₂ → Bool) (u : Node I O (k₁ + K.n + k₂)) :
    pastedRegion (K := dualPort K) (fun z => !(W₁ (undualNode z))) (fun z => !(W₂ (undualNode z)))
      (dualNode u) = !(pastedRegion W₁ W₂ u) := by
  cases u with
  | inp i => rfl
  | out o => rfl
  | mid x =>
    simp only [dualNode, pastedRegion, dualPort, undualNode]
    by_cases h₁ : (x : Nat) < k₁
    · simp [h₁]
    · by_cases h₂ : (x : Nat) < k₁ + K.n <;> simp [h₁, h₂]

private theorem pastedStrategy_dual {I K O : PortSig} {k₁ k₂ : Nat}
    (σ₁ : Node I K k₁ → Node I K k₁) (σ₂ : Node K O k₂ → Node K O k₂)
    (u : Node I O (k₁ + K.n + k₂)) :
    pastedStrategy (K := dualPort K)
      (fun z => dualNode (σ₁ (undualNode z))) (fun z => dualNode (σ₂ (undualNode z)))
      (dualNode u) = dualNode (pastedStrategy σ₁ σ₂ u) := by
  cases u with
  | inp i => exact embedLeft_dualNode _
  | out o => exact embedRight_dualNode _
  | mid x =>
    simp only [dualNode, pastedStrategy, dualPort]
    by_cases h₁ : (x : Nat) < k₁
    · simp only [h₁, ↓reduceDIte, undualNode]
      exact embedLeft_dualNode _
    · by_cases h₂ : (x : Nat) < k₁ + K.n
      · simp only [h₁, h₂, ↓reduceDIte, undualNode]
        exact embedRight_dualNode _
      · simp only [h₁, h₂, ↓reduceDIte, undualNode]
        exact embedRight_dualNode _

private theorem pastedRank_dual {I K O : PortSig} {k₁ k₂ : Nat}
    (r₁ : Node I K k₁ → Nat) (r₂ : Node K O k₂ → Nat) (R₂ : Nat)
    (u : Node I O (k₁ + K.n + k₂)) :
    pastedRank (K := dualPort K) (fun z => r₁ (undualNode z)) (fun z => r₂ (undualNode z)) R₂
      (dualNode u) = pastedRank r₁ r₂ R₂ u := by
  cases u with
  | inp i => rfl
  | out o => rfl
  | mid x =>
    simp only [dualNode, pastedRank, dualPort, undualNode]
    by_cases h₁ : (x : Nat) < k₁
    · simp [h₁]
    · by_cases h₂ : (x : Nat) < k₁ + K.n <;> simp [h₁, h₂]

/-- **Linear Horizontal Pasting for Dual Odd Certificates (`oddCert_hcomp_linear`)**:
Derived directly from `OpenFixDoubleCat.cert_hcomp_linear` via `dualOpenSys`. -/
theorem oddCert_hcomp_linear {I K O : PortSig}
    (M₁ : OpenParitySys I K) (M₂ : OpenParitySys K O) (R₂ : Nat)
    (hff : FeedForward M₁)
    {W₁ : Node I K M₁.k → Bool} {W₂ : Node K O M₂.k → Bool}
    {σ₁ : Node I K M₁.k → Node I K M₁.k} {σ₂ : Node K O M₂.k → Node K O M₂.k}
    {r₁ : Node I K M₁.k → Nat} {r₂ : Node K O M₂.k → Nat}
    (hcompat : ∀ j : Fin K.n, W₁ (.out j) = false → W₂ (.inp j) = false)
    (hbound : ∀ u, W₂ u = false → r₂ u < R₂)
    (c₁ : OddOpenParityCert M₁ W₁ σ₁ r₁)
    (c₂ : OddOpenParityCert M₂ W₂ σ₂ r₂) :
    OddOpenParityCert (hcomp M₁ M₂)
      (pastedRegion W₁ W₂) (pastedStrategy σ₁ σ₂) (pastedRank r₁ r₂ R₂) := by
  have hffD : FeedForward (dualOpenSys M₁) := fun j v => hff j (undualNode v)
  have hcompatD : InterfaceCompat (fun z => !(W₁ (undualNode z))) (fun z => !(W₂ (undualNode z))) := by
    intro j hj
    have h1 : W₁ (.out j) = false := by cases h : W₁ (.out j) <;> simp_all [undualNode]
    simp [undualNode, hcompat j h1]
  have hboundD : ∀ u, !(W₂ (undualNode u)) = true → r₂ (undualNode u) < R₂ := by
    intro u hu
    have h1 : W₂ (undualNode u) = false := by cases h : W₂ (undualNode u) <;> simp_all
    exact hbound (undualNode u) h1
  let W₁D : Node (dualPort I) (dualPort K) (dualOpenSys M₁).k → Bool := fun z => !(W₁ (undualNode z))
  let W₂D : Node (dualPort K) (dualPort O) (dualOpenSys M₂).k → Bool := fun z => !(W₂ (undualNode z))
  let σ₁D : Node (dualPort I) (dualPort K) (dualOpenSys M₁).k → Node (dualPort I) (dualPort K) (dualOpenSys M₁).k :=
    fun z => dualNode (σ₁ (undualNode z))
  let σ₂D : Node (dualPort K) (dualPort O) (dualOpenSys M₂).k → Node (dualPort K) (dualPort O) (dualOpenSys M₂).k :=
    fun z => dualNode (σ₂ (undualNode z))
  let r₁D : Node (dualPort I) (dualPort K) (dualOpenSys M₁).k → Nat := fun z => r₁ (undualNode z)
  let r₂D : Node (dualPort K) (dualPort O) (dualOpenSys M₂).k → Nat := fun z => r₂ (undualNode z)
  have hD : OpenParityCert (hcomp (dualOpenSys M₁) (dualOpenSys M₂))
      (pastedRegion (K := dualPort K) W₁D W₂D)
      (pastedStrategy (K := dualPort K) σ₁D σ₂D)
      (pastedRank (K := dualPort K) r₁D r₂D R₂) :=
    cert_hcomp_linear (dualOpenSys M₁) (dualOpenSys M₂) R₂ hffD hcompatD hboundD
      c₁.toDual c₂.toDual
  let dn : Node I O (M₁.k + K.n + M₂.k) → Node (dualPort I) (dualPort O) (hcomp (dualOpenSys M₁) (dualOpenSys M₂)).k :=
    fun x => dualNode x
  have hPR : ∀ x : Node I O (M₁.k + K.n + M₂.k),
      pastedRegion (K := dualPort K) W₁D W₂D (dn x) = !(pastedRegion W₁ W₂ x) :=
    fun x => pastedRegion_dual W₁ W₂ x
  have hPS : ∀ x : Node I O (M₁.k + K.n + M₂.k),
      pastedStrategy (K := dualPort K) σ₁D σ₂D (dn x) = dn (pastedStrategy σ₁ σ₂ x) :=
    fun x => pastedStrategy_dual σ₁ σ₂ x
  have hPK : ∀ x : Node I O (M₁.k + K.n + M₂.k),
      pastedRank (K := dualPort K) r₁D r₂D R₂ (dn x) = pastedRank r₁ r₂ R₂ x :=
    fun x => pastedRank_dual r₁ r₂ R₂ x
  have hPrio : ∀ x : Node I O (M₁.k + K.n + M₂.k),
      (hcomp (dualOpenSys M₁) (dualOpenSys M₂)).prio (dn x) = (hcomp M₁ M₂).prio x + 1 :=
    fun x => dual_hcomp_prio M₁ M₂ x
  have hOwn : ∀ x : Node I O (M₁.k + K.n + M₂.k),
      (hcomp (dualOpenSys M₁) (dualOpenSys M₂)).owner (dn x) = !((hcomp M₁ M₂).owner x) :=
    fun x => dual_hcomp_owner M₁ M₂ x
  have hEdge : ∀ x y : Node I O (M₁.k + K.n + M₂.k),
      (hcomp (dualOpenSys M₁) (dualOpenSys M₂)).edge (dn x) (dn y) = true ↔
      (hcomp M₁ M₂).edge x y = true :=
    fun x y => dual_hcomp_edge_iff M₁ M₂ x y
  have hExit : ∀ x : Node I O (M₁.k + K.n + M₂.k), (dn x).isExit = x.isExit :=
    fun x => dualNode_isExit x
  have hStepBack : ∀ (u v : Node I O (M₁.k + K.n + M₂.k)),
      IntervalStep (hcomp (dualOpenSys M₁) (dualOpenSys M₂))
        (pastedRegion (K := dualPort K) W₁D W₂D)
        (pastedRank (K := dualPort K) r₁D r₂D R₂)
        (dn u) (dn v) →
      OddIntervalStep (hcomp M₁ M₂) (pastedRegion W₁ W₂) (pastedRank r₁ r₂ R₂) u v := by
    intro u v h
    rcases h with hlt | ⟨hle, hev, hmx⟩
    · rw [hPK v, hPK u] at hlt; exact Or.inl hlt
    · rw [hPK u, hPK v] at hle
      rw [hPrio v] at hev
      refine Or.inr ⟨hle, by omega, fun w hw h1 h2 => ?_⟩
      have hwD : pastedRegion (K := dualPort K) W₁D W₂D (dn w) = true := by rw [hPR w, hw]; rfl
      have h1D : pastedRank (K := dualPort K) r₁D r₂D R₂ (dn u) ≤
          pastedRank (K := dualPort K) r₁D r₂D R₂ (dn w) := by rw [hPK u, hPK w]; exact h1
      have h2D : pastedRank (K := dualPort K) r₁D r₂D R₂ (dn w) ≤
          pastedRank (K := dualPort K) r₁D r₂D R₂ (dn v) := by rw [hPK w, hPK v]; exact h2
      have := hmx (dn w) hwD h1D h2D
      rw [hPrio w, hPrio v] at this; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hw hne ho
    have hwD : pastedRegion (K := dualPort K) W₁D W₂D (dn u) = true := by rw [hPR u, hw]; rfl
    have hneD : (dn u).isExit = false := (hExit u).trans hne
    have hoD : (hcomp (dualOpenSys M₁) (dualOpenSys M₂)).owner (dn u) = false := by
      rw [hOwn u, ho]; rfl
    obtain ⟨heD, hw'D⟩ := hD.even_move (dn u) hwD hneD hoD
    rw [hPS u] at heD hw'D
    rw [hPR _] at hw'D
    exact ⟨(hEdge u _).mp heD, by cases h : pastedRegion W₁ W₂ (pastedStrategy σ₁ σ₂ u) <;> simp_all⟩
  · intro u v hw hne ho he
    have hwD : pastedRegion (K := dualPort K) W₁D W₂D (dn u) = true := by rw [hPR u, hw]; rfl
    have hneD : (dn u).isExit = false := (hExit u).trans hne
    have hoD : (hcomp (dualOpenSys M₁) (dualOpenSys M₂)).owner (dn u) = true := by
      rw [hOwn u, ho]; rfl
    have hvD := hD.odd_closed (dn u) (dn v) hwD hneD hoD ((hEdge u v).mpr he)
    rw [hPR v] at hvD
    cases h : pastedRegion W₁ W₂ v <;> simp_all
  · intro u hw hne ho
    have hwD : pastedRegion (K := dualPort K) W₁D W₂D (dn u) = true := by rw [hPR u, hw]; rfl
    have hneD : (dn u).isExit = false := (hExit u).trans hne
    have hoD : (hcomp (dualOpenSys M₁) (dualOpenSys M₂)).owner (dn u) = false := by
      rw [hOwn u, ho]; rfl
    have hpD := hD.even_progress (dn u) hwD hneD hoD
    rw [hPS u] at hpD
    exact hStepBack u (pastedStrategy σ₁ σ₂ u) hpD
  · intro u v hw hne ho he
    have hwD : pastedRegion (K := dualPort K) W₁D W₂D (dn u) = true := by rw [hPR u, hw]; rfl
    have hneD : (dn u).isExit = false := (hExit u).trans hne
    have hoD : (hcomp (dualOpenSys M₁) (dualOpenSys M₂)).owner (dn u) = true := by
      rw [hOwn u, ho]; rfl
    exact hStepBack u v (hD.odd_progress (dn u) (dn v) hwD hneD hoD ((hEdge u v).mpr he))

private theorem dualPort_empty : dualPort emptyPort = emptyPort := by
  unfold dualPort emptyPort
  congr 1 <;> (funext i; exact Fin.elim0 i)

/-- **Max-Parity Infinite-Play Soundness for Odd Certificates (`oddCert_no_even_limsup`)**:
In any closed system (`O = emptyPort`), no infinite play consistent with Odd's strategy `σO`
on `W = false` can have an even limsup priority. -/
theorem oddCert_no_even_limsup {I : PortSig} {M : OpenParitySys I emptyPort}
    {W : Node I emptyPort M.k → Bool} {σO : Node I emptyPort M.k → Node I emptyPort M.k}
    {rankO : Node I emptyPort M.k → Nat}
    (cert : OddOpenParityCert M W σO rankO)
    (π : Nat → Node I emptyPort M.k)
    (hinit : W (π 0) = false)
    (hstep : ∀ t, W (π t) = false ∧ M.edge (π t) (π (t + 1)) = true ∧
      (M.owner (π t) = true → π (t + 1) = σO (π t)))
    (p : Nat) (heven : p % 2 = 0) :
    ¬ (∃ T₀, (∀ t, T₀ ≤ t → M.prio (π t) ≤ p) ∧ (∀ T, ∃ t, T ≤ t ∧ M.prio (π t) = p)) := by
  rintro ⟨T₀, hle, hinf⟩
  have hprio : ∀ x : Node I emptyPort M.k, (dualOpenSys M).prio (dualNode x) = M.prio x + 1 :=
    fun x => by cases x <;> rfl
  have hown : ∀ x : Node I emptyPort M.k, (dualOpenSys M).owner (dualNode x) = !(M.owner x) :=
    fun x => by cases x <;> rfl
  have hplayD : (!(W (undualNode (dualNode (π 0)))) = true) ∧
      ∀ t, (!(W (undualNode (dualNode (π t)))) = true) ∧
        (dualNode (π t)).isExit = false ∧
        (dualOpenSys M).edge (dualNode (π t)) (dualNode (π (t + 1))) = true ∧
        ((dualOpenSys M).owner (dualNode (π t)) = false →
          dualNode (π (t + 1)) = dualNode (σO (undualNode (dualNode (π t))))) := by
    refine ⟨by rw [undual_dual, hinit]; rfl, fun t => ?_⟩
    obtain ⟨hwt, het, hσt⟩ := hstep t
    refine ⟨by rw [undual_dual, hwt]; rfl,
      (dualNode_isExit (π t)).trans (closed_not_exit _),
      by change M.edge (undualNode (dualNode (π t))) (undualNode (dualNode (π (t + 1)))) = true
         rw [undual_dual, undual_dual]; exact het,
      ?_⟩
    intro hoD
    have hoD' : (!M.owner (π t)) = false := (hown (π t)).symm.trans hoD
    have ho : M.owner (π t) = true := by cases h : M.owner (π t) <;> simp_all
    rw [undual_dual, hσt ho]
  have hgen : ∀ (O' : PortSig) (M' : OpenParitySys (dualPort I) O')
      (W' : Node (dualPort I) O' M'.k → Bool)
      (σ' : Node (dualPort I) O' M'.k → Node (dualPort I) O' M'.k)
      (r' : Node (dualPort I) O' M'.k → Nat)
      (π' : Nat → Node (dualPort I) O' M'.k),
      O' = emptyPort → OpenParityCert M' W' σ' r' →
      (W' (π' 0) = true ∧ ∀ t, W' (π' t) = true ∧ (π' t).isExit = false ∧
        M'.edge (π' t) (π' (t + 1)) = true ∧ (M'.owner (π' t) = false → π' (t + 1) = σ' (π' t))) →
      ∀ q, q % 2 = 1 →
      ¬ (∃ T₀, (∀ t, T₀ ≤ t → M'.prio (π' t) ≤ q) ∧ (∀ T, ∃ t, T ≤ t ∧ M'.prio (π' t) = q)) := by
    rintro O' M' W' σ' r' π' rfl hc ⟨h0, hst⟩ q hq
    exact cert_no_odd_limsup hc π' ⟨h0, hst⟩ q hq
  apply hgen (dualPort emptyPort) (dualOpenSys M)
    (fun u => !(W (undualNode u))) (fun u => dualNode (σO (undualNode u)))
    (fun u => rankO (undualNode u)) (fun t => dualNode (π t))
    dualPort_empty cert.toDual hplayD (p + 1) (by omega)
  refine ⟨T₀, fun t ht => ?_, fun T => ?_⟩
  · rw [hprio]; have := hle t ht; omega
  · obtain ⟨t, ht, hp⟩ := hinf T
    exact ⟨t, ht, by rw [hprio, hp]⟩

/-! #### Symmetric Odd Dominion & Two-Sided Exact Zielonka Solver (`zielonkaBoth`) -/

/-- List-based Odd interval progress condition on sub-game `S`. -/
private def OddOpenStep {I O : PortSig} (M : OpenParitySys I O) (W : List (Node I O M.k))
    (rank : Node I O M.k → Nat) (u v : Node I O M.k) : Prop :=
  rank v < rank u ∨
  (rank u ≤ rank v ∧ M.prio v % 2 = 1 ∧
   ∀ w ∈ W, rank u ≤ rank w → rank w ≤ rank v → M.prio w ≤ M.prio v)

/-- Certified Odd dominion inside sub-game node list `S`. -/
private structure OddDom {I O : PortSig} (M : OpenParitySys I O)
    (S V : List (Node I O M.k)) (σ : Node I O M.k → Node I O M.k)
    (rank : Node I O M.k → Nat) (bound : Nat) : Prop where
  nd : V.Nodup
  sub : V ⊆ S
  bounded : ∀ u ∈ V, rank u < bound
  odd_move : ∀ u ∈ V, u.isExit = false → M.owner u = true →
    M.edge u (σ u) = true ∧ σ u ∈ V ∧ OddOpenStep M V rank u (σ u)
  even_closed : ∀ u ∈ V, u.isExit = false → M.owner u = false →
    ∀ v ∈ S, M.edge u v = true → v ∈ V ∧ OddOpenStep M V rank u v

/-- Predicate: non-exit vertex `u ∈ S \ B` is attracted in 1 step by Odd into `B`. -/
private def oddDraws {I O : PortSig} (M : OpenParitySys I O) (S B : List (Node I O M.k))
    (u : Node I O M.k) : Bool :=
  decide (u ∉ B ∧ u.isExit = false ∧
    if M.owner u = true then ∃ v ∈ B, M.edge u v = true
    else ∀ v ∈ S, M.edge u v = true → v ∈ B)

private theorem oddAttr_stop {I O : PortSig} {M : OpenParitySys I O}
    {S B : List (Node I O M.k)} (hfind : S.find? (oddDraws M S B) = none) :
    ∀ u ∈ listDiff S B, u.isExit = false → M.owner u = true → ∀ v ∈ B, M.edge u v = false := by
  intro u hu hne ho v hv
  cases he : M.edge u v
  · rfl
  · exfalso
    obtain ⟨huS, huB⟩ := mem_listDiff.mp hu
    have hnone := List.find?_eq_none.mp hfind u huS
    have htrue : oddDraws M S B u = true := by
      unfold oddDraws; apply decide_eq_true
      exact ⟨huB, hne, by rw [ite_eq_left ho]; exact ⟨v, hv, he⟩⟩
    exact hnone htrue

private theorem oddAttr_step_dom {I O : PortSig} {M : OpenParitySys I O}
    {S B : List (Node I O M.k)} {σ : Node I O M.k → Node I O M.k}
    {rank : Node I O M.k → Nat} {bound : Nat} {x : Node I O M.k}
    (hdom : OddDom M S B σ rank bound)
    (hfind : S.find? (oddDraws M S B) = some x) :
    let target : Node I O M.k :=
      if M.owner x = true then (B.find? fun v => M.edge x v).getD x else x
    OddDom M S (x :: B) (fun u => if u = x then target else σ u)
      (fun u => if u = x then bound else rank u) (bound + 1) := by
  have hxS : x ∈ S := List.mem_of_find?_eq_some hfind
  have hxProps := of_decide_eq_true (List.find?_some (p := oddDraws M S B) hfind)
  obtain ⟨hxNotB, _, hxForce⟩ := hxProps
  have hnd' : (x :: B).Nodup := List.nodup_cons.mpr ⟨hxNotB, hdom.nd⟩
  have hsub' : x :: B ⊆ S := List.cons_subset.mpr ⟨hxS, hdom.sub⟩
  let target : Node I O M.k :=
    if M.owner x = true then (B.find? fun v => M.edge x v).getD x else x
  let σ' : Node I O M.k → Node I O M.k := fun u => if u = x then target else σ u
  let rank' : Node I O M.k → Nat := fun u => if u = x then bound else rank u
  change OddDom M S (x :: B) σ' rank' (bound + 1)
  have hstepLift : ∀ u v, u ∈ B → v ∈ B → OddOpenStep M B rank u v → OddOpenStep M (x :: B) rank' u v := by
    intro u v hu hv hst
    have hux : u ≠ x := fun h => hxNotB (h ▸ hu)
    have hvx : v ≠ x := fun h => hxNotB (h ▸ hv)
    unfold OddOpenStep
    simp only [rank', hux, hvx, ↓reduceIte]
    rcases hst with hlt | ⟨hle, hodd, hmax⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨hle, hodd, fun w hw hw1 hw2 => ?_⟩
      rcases List.mem_cons.mp hw with hwx | hwB
      · subst w; simp only [↓reduceIte] at hw2; have := hdom.bounded v hv; omega
      · have hwx : w ≠ x := fun h => hxNotB (h ▸ hwB)
        simp only [hwx, ↓reduceIte] at hw1 hw2
        exact hmax w hwB hw1 hw2
  refine ⟨hnd', hsub', ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with hux | huB
    · subst u; simp [rank']
    · have hux : u ≠ x := fun h => hxNotB (h ▸ huB)
      simp only [rank', hux, ↓reduceIte]; have := hdom.bounded u huB; omega
  · intro u hu hne ho
    rcases List.mem_cons.mp hu with hux | huB
    · subst u
      rw [ite_eq_left ho] at hxForce
      obtain ⟨v0, hv0B, he0⟩ := hxForce
      cases hfb : B.find? (fun v => M.edge x v) with
      | none => exact False.elim (List.find?_eq_none.mp hfb v0 hv0B he0)
      | some v =>
        have hvB : v ∈ B := List.mem_of_find?_eq_some hfb
        have hvE : M.edge x v = true := List.find?_some (p := fun y => M.edge x y) hfb
        have hvx : v ≠ x := fun h => hxNotB (h ▸ hvB)
        have hσx : σ' x = v := by simp [σ', target, ho, hfb]
        rw [hσx]
        refine ⟨hvE, List.mem_cons_of_mem x hvB, Or.inl ?_⟩
        simp only [rank', ↓reduceIte, hvx]; exact hdom.bounded v hvB
    · have hux : u ≠ x := fun h => hxNotB (h ▸ huB)
      obtain ⟨he, hσB, hst⟩ := hdom.odd_move u huB hne ho
      have hσu : σ' u = σ u := by simp [σ', hux]
      rw [hσu]
      exact ⟨he, List.mem_cons_of_mem x hσB, hstepLift u (σ u) huB hσB hst⟩
  · intro u hu hne ho v hvS hvE
    rcases List.mem_cons.mp hu with hux | huB
    · subst u
      have hno : M.owner x ≠ true := by rw [ho]; decide
      rw [ite_eq_right hno] at hxForce
      have hvB : v ∈ B := hxForce v hvS hvE
      have hvx : v ≠ x := fun h => hxNotB (h ▸ hvB)
      refine ⟨List.mem_cons_of_mem x hvB, Or.inl ?_⟩
      simp only [rank', ↓reduceIte, hvx]; exact hdom.bounded v hvB
    · obtain ⟨hvB, hst⟩ := hdom.even_closed u huB hne ho v hvS hvE
      exact ⟨List.mem_cons_of_mem x hvB, hstepLift u v huB hvB hst⟩

/-- Grow a certified Odd dominion `B` by adding 1-step Odd-attracted non-exit vertices. -/
private def oddAttrDom {I O : PortSig} (M : OpenParitySys I O) (S : List (Node I O M.k))
    (ndS : S.Nodup) :
    (fuel : Nat) →
    (B : List (Node I O M.k)) → (σ : Node I O M.k → Node I O M.k) →
    (rank : Node I O M.k → Nat) → (bound : Nat) →
    OddDom M S B σ rank bound → S.length ≤ B.length + fuel →
    { r : List (Node I O M.k) × (Node I O M.k → Node I O M.k) × (Node I O M.k → Nat) × Nat //
      OddDom M S r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
      B ⊆ r.1 ∧
      (∀ u ∈ r.1, u ∉ B → u.isExit = false) ∧
      (∀ u ∈ listDiff S r.1, u.isExit = false → M.owner u = true → ∀ v ∈ r.1, M.edge u v = false) }
  | 0, B, σ, rank, bound, hdom, hf => by
    match hfind : S.find? (oddDraws M S B) with
    | none =>
      exact ⟨(B, σ, rank, bound), hdom, fun _ h => h, fun _ h1 h2 => absurd h1 h2, oddAttr_stop hfind⟩
    | some x =>
      have hxS : x ∈ S := List.mem_of_find?_eq_some hfind
      have hxNotB : x ∉ B := (of_decide_eq_true (List.find?_some (p := oddDraws M S B) hfind)).1
      have hlen := (List.nodup_cons.mpr ⟨hxNotB, hdom.nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hxS, hdom.sub⟩)
      exact False.elim (by simp only [List.length_cons] at hlen; omega)
  | f + 1, B, σ, rank, bound, hdom, hf => by
    match hfind : S.find? (oddDraws M S B) with
    | none =>
      exact ⟨(B, σ, rank, bound), hdom, fun _ h => h, fun _ h1 h2 => absurd h1 h2, oddAttr_stop hfind⟩
    | some x =>
      have hxNe : x.isExit = false := (of_decide_eq_true (List.find?_some (p := oddDraws M S B) hfind)).2.1
      let target : Node I O M.k :=
        if M.owner x = true then (B.find? fun v => M.edge x v).getD x else x
      let res := oddAttrDom M S ndS f (x :: B)
        (fun u => if u = x then target else σ u)
        (fun u => if u = x then bound else rank u)
        (bound + 1) (oddAttr_step_dom hdom hfind) (by simp only [List.length_cons]; omega)
      refine ⟨res.val, res.property.1, fun u hu => res.property.2.1 (List.mem_cons_of_mem x hu), ?_, res.property.2.2.2⟩
      intro u hu hnotB
      by_cases hux : u = x
      · subst u; exact hxNe
      · exact res.property.2.2.1 u hu (by simp [hux, hnotB])

/-- Lifting an Even dominion from `S \ T` to `S` past an Odd attractor `T`. -/
private theorem liftPastOddAttr {I O : PortSig} {M : OpenParitySys I O}
    {S T W : List (Node I O M.k)} {σ : Node I O M.k → Node I O M.k}
    {rank : Node I O M.k → Nat} {bound : Nat}
    (hstop : ∀ u ∈ listDiff S T, u.isExit = false → M.owner u = true → ∀ v ∈ T, M.edge u v = false)
    (hdom : OpenDom M (listDiff S T) W σ rank bound) :
    OpenDom M S W σ rank bound where
  nd := hdom.nd
  sub := fun u hu => (mem_listDiff.mp (hdom.sub hu)).1
  bounded := hdom.bounded
  even_move := hdom.even_move
  odd_closed := fun u hu hne ho v hvS hvE => by
    have hvNotT : v ∉ T := fun hvT => by
      have := hstop u (hdom.sub hu) hne ho v hvT
      rw [hvE] at this; cases this
    exact hdom.odd_closed u hu hne ho v (mem_listDiff.mpr ⟨hvS, hvNotT⟩) hvE

/-- Lifting an Odd dominion from `S \ T` to `S` past an Even attractor `T`. -/
private theorem liftOddPastEvenAttr {I O : PortSig} {M : OpenParitySys I O}
    {S T V : List (Node I O M.k)} {σ : Node I O M.k → Node I O M.k}
    {rank : Node I O M.k → Nat} {bound : Nat}
    (hstop : ∀ u ∈ listDiff S T, u.isExit = false → M.owner u = false → ∀ v ∈ T, M.edge u v = false)
    (hdom : OddDom M (listDiff S T) V σ rank bound) :
    OddDom M S V σ rank bound where
  nd := hdom.nd
  sub := fun u hu => (mem_listDiff.mp (hdom.sub hu)).1
  bounded := hdom.bounded
  odd_move := hdom.odd_move
  even_closed := fun u hu hne ho v hvS hvE => by
    have hvNotT : v ∉ T := fun hvT => by
      have := hstop u (hdom.sub hu) hne ho v hvT
      rw [hvE] at this; cases this
    exact hdom.even_closed u hu hne ho v (mem_listDiff.mpr ⟨hvS, hvNotT⟩) hvE

/-- Pasting an Even dominion `U` on `S \ B` strictly above a closed Even dominion `B` on `S`
by shifting `U`'s ranks by `+ boundB`. -/
private theorem pasteOpenDom {I O : PortSig} {M : OpenParitySys I O}
    {S B U : List (Node I O M.k)}
    {σB σU : Node I O M.k → Node I O M.k}
    {rankB rankU : Node I O M.k → Nat} {boundB boundU : Nat}
    (hB : OpenDom M S B σB rankB boundB)
    (hU : OpenDom M (listDiff S B) U σU rankU boundU) :
    OpenDom M S (B ++ U)
      (fun u => if u ∈ B then σB u else σU u)
      (fun u => if u ∈ B then rankB u else rankU u + boundB)
      (boundB + boundU) := by
  have hdisj : ∀ x ∈ B, x ∉ U := fun x hxB hxU => (mem_listDiff.mp (hU.sub hxU)).2 hxB
  have hnd : (B ++ U).Nodup := List.nodup_append.mpr ⟨hB.nd, hU.nd, fun x hx y hy heq => hdisj x hx (heq ▸ hy)⟩
  have hsub : B ++ U ⊆ S := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact hB.sub h1
    · exact (mem_listDiff.mp (hU.sub h2)).1
  let rank' := fun u => if u ∈ B then rankB u else rankU u + boundB
  have hstepB : ∀ u v, u ∈ B → v ∈ B → OpenStep M B rankB u v → OpenStep M (B ++ U) rank' u v := by
    intro u v hu hv hst
    unfold OpenStep
    simp only [rank', hu, hv, ↓reduceIte]
    rcases hst with hlt | ⟨hle, hev, hmax⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨hle, hev, fun w hw hw1 hw2 => ?_⟩
      rcases List.mem_append.mp hw with hwB | hwU
      · simp only [hwB, ↓reduceIte] at hw1 hw2
        exact hmax w hwB hw1 hw2
      · exfalso
        have hwNotB : w ∉ B := fun h => hdisj w h hwU
        simp only [hwNotB, ↓reduceIte] at hw2
        have := hB.bounded v hv; omega
  have hstepU : ∀ u v, u ∈ U → v ∈ U → OpenStep M U rankU u v → OpenStep M (B ++ U) rank' u v := by
    intro u v hu hv hst
    have huNotB : u ∉ B := fun h => hdisj u h hu
    have hvNotB : v ∉ B := fun h => hdisj v h hv
    unfold OpenStep
    simp only [rank', huNotB, hvNotB, ↓reduceIte]
    rcases hst with hlt | ⟨hle, hev, hmax⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, hev, fun w hw hw1 hw2 => ?_⟩
      rcases List.mem_append.mp hw with hwB | hwU
      · exfalso
        simp only [hwB, ↓reduceIte] at hw1
        have := hB.bounded w hwB; omega
      · have hwNotB : w ∉ B := fun h => hdisj w h hwU
        simp only [hwNotB, ↓reduceIte] at hw1 hw2
        exact hmax w hwU (by omega) (by omega)
  refine ⟨hnd, hsub, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · simp only [h1, ↓reduceIte]; have := hB.bounded u h1; omega
    · have huNotB : u ∉ B := fun h => hdisj u h h2
      simp only [huNotB, ↓reduceIte]; have := hU.bounded u h2; omega
  · intro u hu hne ho
    rcases List.mem_append.mp hu with h1 | h2
    · obtain ⟨he, hσ, hst⟩ := hB.even_move u h1 hne ho
      simp only [h1, ↓reduceIte]
      exact ⟨he, List.mem_append_left U hσ, hstepB u (σB u) h1 hσ hst⟩
    · have huNotB : u ∉ B := fun h => hdisj u h h2
      obtain ⟨he, hσ, hst⟩ := hU.even_move u h2 hne ho
      simp only [huNotB, ↓reduceIte]
      exact ⟨he, List.mem_append_right B hσ, hstepU u (σU u) h2 hσ hst⟩
  · intro u hu hne ho v hvS hvE
    rcases List.mem_append.mp hu with h1 | h2
    · obtain ⟨hvB, hst⟩ := hB.odd_closed u h1 hne ho v hvS hvE
      exact ⟨List.mem_append_left U hvB, hstepB u v h1 hvB hst⟩
    · have huNotB : u ∉ B := fun h => hdisj u h h2
      by_cases hvB : v ∈ B
      · refine ⟨List.mem_append_left U hvB, Or.inl ?_⟩
        simp only [hvB, huNotB, ↓reduceIte]
        have := hB.bounded v hvB; omega
      · obtain ⟨hvU, hst⟩ := hU.odd_closed u h2 hne ho v (mem_listDiff.mpr ⟨hvS, hvB⟩) hvE
        exact ⟨List.mem_append_right B hvU, hstepU u v h2 hvU hst⟩

/-- Pasting an Odd dominion `U` on `S \ B` strictly above a closed Odd dominion `B` on `S`. -/
private theorem pasteOddDom {I O : PortSig} {M : OpenParitySys I O}
    {S B U : List (Node I O M.k)}
    {σB σU : Node I O M.k → Node I O M.k}
    {rankB rankU : Node I O M.k → Nat} {boundB boundU : Nat}
    (hB : OddDom M S B σB rankB boundB)
    (hU : OddDom M (listDiff S B) U σU rankU boundU) :
    OddDom M S (B ++ U)
      (fun u => if u ∈ B then σB u else σU u)
      (fun u => if u ∈ B then rankB u else rankU u + boundB)
      (boundB + boundU) := by
  have hdisj : ∀ x ∈ B, x ∉ U := fun x hxB hxU => (mem_listDiff.mp (hU.sub hxU)).2 hxB
  have hnd : (B ++ U).Nodup := List.nodup_append.mpr ⟨hB.nd, hU.nd, fun x hx y hy heq => hdisj x hx (heq ▸ hy)⟩
  have hsub : B ++ U ⊆ S := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact hB.sub h1
    · exact (mem_listDiff.mp (hU.sub h2)).1
  let rank' := fun u => if u ∈ B then rankB u else rankU u + boundB
  have hstepB : ∀ u v, u ∈ B → v ∈ B → OddOpenStep M B rankB u v → OddOpenStep M (B ++ U) rank' u v := by
    intro u v hu hv hst
    unfold OddOpenStep
    simp only [rank', hu, hv, ↓reduceIte]
    rcases hst with hlt | ⟨hle, hodd, hmax⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨hle, hodd, fun w hw hw1 hw2 => ?_⟩
      rcases List.mem_append.mp hw with hwB | hwU
      · simp only [hwB, ↓reduceIte] at hw1 hw2
        exact hmax w hwB hw1 hw2
      · exfalso
        have hwNotB : w ∉ B := fun h => hdisj w h hwU
        simp only [hwNotB, ↓reduceIte] at hw2
        have := hB.bounded v hv; omega
  have hstepU : ∀ u v, u ∈ U → v ∈ U → OddOpenStep M U rankU u v → OddOpenStep M (B ++ U) rank' u v := by
    intro u v hu hv hst
    have huNotB : u ∉ B := fun h => hdisj u h hu
    have hvNotB : v ∉ B := fun h => hdisj v h hv
    unfold OddOpenStep
    simp only [rank', huNotB, hvNotB, ↓reduceIte]
    rcases hst with hlt | ⟨hle, hodd, hmax⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, hodd, fun w hw hw1 hw2 => ?_⟩
      rcases List.mem_append.mp hw with hwB | hwU
      · exfalso
        simp only [hwB, ↓reduceIte] at hw1
        have := hB.bounded w hwB; omega
      · have hwNotB : w ∉ B := fun h => hdisj w h hwU
        simp only [hwNotB, ↓reduceIte] at hw1 hw2
        exact hmax w hwU (by omega) (by omega)
  refine ⟨hnd, hsub, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · simp only [h1, ↓reduceIte]; have := hB.bounded u h1; omega
    · have huNotB : u ∉ B := fun h => hdisj u h h2
      simp only [huNotB, ↓reduceIte]; have := hU.bounded u h2; omega
  · intro u hu hne ho
    rcases List.mem_append.mp hu with h1 | h2
    · obtain ⟨he, hσ, hst⟩ := hB.odd_move u h1 hne ho
      simp only [h1, ↓reduceIte]
      exact ⟨he, List.mem_append_left U hσ, hstepB u (σB u) h1 hσ hst⟩
    · have huNotB : u ∉ B := fun h => hdisj u h h2
      obtain ⟨he, hσ, hst⟩ := hU.odd_move u h2 hne ho
      simp only [huNotB, ↓reduceIte]
      exact ⟨he, List.mem_append_right B hσ, hstepU u (σU u) h2 hσ hst⟩
  · intro u hu hne ho v hvS hvE
    rcases List.mem_append.mp hu with h1 | h2
    · obtain ⟨hvB, hst⟩ := hB.even_closed u h1 hne ho v hvS hvE
      exact ⟨List.mem_append_left U hvB, hstepB u v h1 hvB hst⟩
    · have huNotB : u ∉ B := fun h => hdisj u h h2
      by_cases hvB : v ∈ B
      · refine ⟨List.mem_append_left U hvB, Or.inl ?_⟩
        simp only [hvB, huNotB, ↓reduceIte]
        have := hB.bounded v hvB; omega
      · obtain ⟨hvU, hst⟩ := hU.even_closed u h2 hne ho v (mem_listDiff.mpr ⟨hvS, hvB⟩) hvE
        exact ⟨List.mem_append_right B hvU, hstepU u v h2 hvU hst⟩

/-- Build the Even attractor `A` to a single even-priority apex `x ∈ S` (where `x` has max
priority in `S` and `M.prio x % 2 = 0`), placing `A \ {x}` at ranks `0 .. |A|-2` in order of
addition so every vertex in `A \ {x}` either steps straight to `x` or strictly descends. -/
private structure ApexBasin {I O : PortSig} (M : OpenParitySys I O)
    (S : List (Node I O M.k)) (x : Node I O M.k)
    (B : List (Node I O M.k)) (σ : Node I O M.k → Node I O M.k)
    (rank : Node I O M.k → Nat) (bound : Nat) : Prop where
  nd : B.Nodup
  sub : B ⊆ S
  xMem : x ∈ B
  bounded : ∀ u ∈ B, u ≠ x → rank u < bound
  even_move : ∀ u ∈ B, u ≠ x → u.isExit = false → M.owner u = false →
    M.edge u (σ u) = true ∧ σ u ∈ B ∧ (σ u = x ∨ rank (σ u) < rank u)
  odd_closed : ∀ u ∈ B, u ≠ x → u.isExit = false → M.owner u = true →
    ∀ v ∈ S, M.edge u v = true → v ∈ B ∧ (v = x ∨ rank v < rank u)

private theorem evenAttrApex_step {I O : PortSig} {M : OpenParitySys I O}
    {S B : List (Node I O M.k)} {x y : Node I O M.k}
    {σ : Node I O M.k → Node I O M.k} {rank : Node I O M.k → Nat} {bound : Nat}
    (hb : ApexBasin M S x B σ rank bound)
    (hfind : S.find? (evenDraws M S B) = some y) :
    let target : Node I O M.k :=
      if M.owner y = false then (B.find? fun v => M.edge y v).getD y else y
    ApexBasin M S x (y :: B) (fun u => if u = y then target else σ u)
      (fun u => if u = y then bound else rank u) (bound + 1) := by
  have hyS : y ∈ S := List.mem_of_find?_eq_some hfind
  have hyProps := of_decide_eq_true (List.find?_some (p := evenDraws M S B) hfind)
  obtain ⟨hyNotB, _, hyForce⟩ := hyProps
  have hnd' : (y :: B).Nodup := List.nodup_cons.mpr ⟨hyNotB, hb.nd⟩
  have hsub' : y :: B ⊆ S := List.cons_subset.mpr ⟨hyS, hb.sub⟩
  let target : Node I O M.k :=
    if M.owner y = false then (B.find? fun v => M.edge y v).getD y else y
  let σ' : Node I O M.k → Node I O M.k := fun u => if u = y then target else σ u
  let rank' : Node I O M.k → Nat := fun u => if u = y then bound else rank u
  change ApexBasin M S x (y :: B) σ' rank' (bound + 1)
  refine ⟨hnd', hsub', List.mem_cons_of_mem y hb.xMem, ?_, ?_, ?_⟩
  · intro u hu hux
    rcases List.mem_cons.mp hu with huy | huB
    · subst u; simp [rank']
    · have huy : u ≠ y := fun h => hyNotB (h ▸ huB)
      simp only [rank', huy, ↓reduceIte]
      have := hb.bounded u huB hux; omega
  · intro u hu hux hne ho
    rcases List.mem_cons.mp hu with huy | huB
    · subst u
      rw [ite_eq_left ho] at hyForce
      obtain ⟨v0, hv0B, he0⟩ := hyForce
      cases hfb : B.find? (fun v => M.edge y v) with
      | none => exact False.elim (List.find?_eq_none.mp hfb v0 hv0B he0)
      | some v =>
        have hvB : v ∈ B := List.mem_of_find?_eq_some hfb
        have hvE : M.edge y v = true := List.find?_some (p := fun z => M.edge y z) hfb
        have hvy : v ≠ y := fun h => hyNotB (h ▸ hvB)
        have hσy : σ' y = v := by simp [σ', target, ho, hfb]
        rw [hσy]
        refine ⟨hvE, List.mem_cons_of_mem y hvB, ?_⟩
        by_cases hvx : v = x
        · exact Or.inl hvx
        · right; simp only [rank', ↓reduceIte, hvy]; exact hb.bounded v hvB hvx
    · have huy : u ≠ y := fun h => hyNotB (h ▸ huB)
      obtain ⟨he, hσB, hst⟩ := hb.even_move u huB hux hne ho
      have hσy : σ u ≠ y := fun h => hyNotB (h ▸ hσB)
      simp only [σ', huy, ↓reduceIte]
      refine ⟨he, List.mem_cons_of_mem y hσB, ?_⟩
      rcases hst with h1 | h2
      · exact Or.inl h1
      · right; simp only [rank', huy, hσy, ↓reduceIte]; exact h2
  · intro u hu hux hne ho v hvS hvE
    rcases List.mem_cons.mp hu with huy | huB
    · subst u
      have hno : M.owner y ≠ false := by rw [ho]; decide
      rw [ite_eq_right hno] at hyForce
      have hvB : v ∈ B := hyForce v hvS hvE
      have hvy : v ≠ y := fun h => hyNotB (h ▸ hvB)
      refine ⟨List.mem_cons_of_mem y hvB, ?_⟩
      by_cases hvx : v = x
      · exact Or.inl hvx
      · right; simp only [rank', ↓reduceIte, hvy]; exact hb.bounded v hvB hvx
    · have huy : u ≠ y := fun h => hyNotB (h ▸ huB)
      obtain ⟨hvB, hst⟩ := hb.odd_closed u huB hux hne ho v hvS hvE
      have hvy : v ≠ y := fun h => hyNotB (h ▸ hvB)
      refine ⟨List.mem_cons_of_mem y hvB, ?_⟩
      rcases hst with h1 | h2
      · exact Or.inl h1
      · right; simp only [rank', huy, hvy, ↓reduceIte]; exact h2

private def evenAttrApex {I O : PortSig} (M : OpenParitySys I O) (S : List (Node I O M.k))
    (ndS : S.Nodup) (x : Node I O M.k) :
    (fuel : Nat) →
    (B : List (Node I O M.k)) → (σ : Node I O M.k → Node I O M.k) →
    (rank : Node I O M.k → Nat) → (bound : Nat) →
    ApexBasin M S x B σ rank bound → S.length ≤ B.length + fuel →
    { r : List (Node I O M.k) × (Node I O M.k → Node I O M.k) × (Node I O M.k → Nat) × Nat //
      ApexBasin M S x r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
      (∀ u ∈ listDiff S r.1, u.isExit = false → M.owner u = false → ∀ v ∈ r.1, M.edge u v = false) }
  | 0, B, σ, rank, bound, hb, hf => by
    match hfind : S.find? (evenDraws M S B) with
    | none => exact ⟨(B, σ, rank, bound), hb, evenAttr_stop hfind⟩
    | some y =>
      have hyS : y ∈ S := List.mem_of_find?_eq_some hfind
      have hyNotB : y ∉ B := (of_decide_eq_true (List.find?_some (p := evenDraws M S B) hfind)).1
      have hlen := (List.nodup_cons.mpr ⟨hyNotB, hb.nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hyS, hb.sub⟩)
      exact False.elim (by simp only [List.length_cons] at hlen; omega)
  | f + 1, B, σ, rank, bound, hb, hf => by
    match hfind : S.find? (evenDraws M S B) with
    | none => exact ⟨(B, σ, rank, bound), hb, evenAttr_stop hfind⟩
    | some y =>
      let target : Node I O M.k :=
        if M.owner y = false then (B.find? fun v => M.edge y v).getD y else y
      exact evenAttrApex M S ndS x f (y :: B)
        (fun u => if u = y then target else σ u)
        (fun u => if u = y then bound else rank u)
        (bound + 1) (evenAttrApex_step hb hfind) (by simp only [List.length_cons]; omega)

/-- Symmetric Odd apex basin to a single odd-priority max apex `x ∈ S`. -/
private structure OddApexBasin {I O : PortSig} (M : OpenParitySys I O)
    (S : List (Node I O M.k)) (x : Node I O M.k)
    (B : List (Node I O M.k)) (σ : Node I O M.k → Node I O M.k)
    (rank : Node I O M.k → Nat) (bound : Nat) : Prop where
  nd : B.Nodup
  sub : B ⊆ S
  xMem : x ∈ B
  bounded : ∀ u ∈ B, u ≠ x → rank u < bound
  odd_move : ∀ u ∈ B, u ≠ x → u.isExit = false → M.owner u = true →
    M.edge u (σ u) = true ∧ σ u ∈ B ∧ (σ u = x ∨ rank (σ u) < rank u)
  even_closed : ∀ u ∈ B, u ≠ x → u.isExit = false → M.owner u = false →
    ∀ v ∈ S, M.edge u v = true → v ∈ B ∧ (v = x ∨ rank v < rank u)

private theorem oddAttrApex_step {I O : PortSig} {M : OpenParitySys I O}
    {S B : List (Node I O M.k)} {x y : Node I O M.k}
    {σ : Node I O M.k → Node I O M.k} {rank : Node I O M.k → Nat} {bound : Nat}
    (hb : OddApexBasin M S x B σ rank bound)
    (hfind : S.find? (oddDraws M S B) = some y) :
    let target : Node I O M.k :=
      if M.owner y = true then (B.find? fun v => M.edge y v).getD y else y
    OddApexBasin M S x (y :: B) (fun u => if u = y then target else σ u)
      (fun u => if u = y then bound else rank u) (bound + 1) := by
  have hyS : y ∈ S := List.mem_of_find?_eq_some hfind
  have hyProps := of_decide_eq_true (List.find?_some (p := oddDraws M S B) hfind)
  obtain ⟨hyNotB, _, hyForce⟩ := hyProps
  have hnd' : (y :: B).Nodup := List.nodup_cons.mpr ⟨hyNotB, hb.nd⟩
  have hsub' : y :: B ⊆ S := List.cons_subset.mpr ⟨hyS, hb.sub⟩
  let target : Node I O M.k :=
    if M.owner y = true then (B.find? fun v => M.edge y v).getD y else y
  let σ' : Node I O M.k → Node I O M.k := fun u => if u = y then target else σ u
  let rank' : Node I O M.k → Nat := fun u => if u = y then bound else rank u
  change OddApexBasin M S x (y :: B) σ' rank' (bound + 1)
  refine ⟨hnd', hsub', List.mem_cons_of_mem y hb.xMem, ?_, ?_, ?_⟩
  · intro u hu hux
    rcases List.mem_cons.mp hu with huy | huB
    · subst u; simp [rank']
    · have huy : u ≠ y := fun h => hyNotB (h ▸ huB)
      simp only [rank', huy, ↓reduceIte]
      have := hb.bounded u huB hux; omega
  · intro u hu hux hne ho
    rcases List.mem_cons.mp hu with huy | huB
    · subst u
      rw [ite_eq_left ho] at hyForce
      obtain ⟨v0, hv0B, he0⟩ := hyForce
      cases hfb : B.find? (fun v => M.edge y v) with
      | none => exact False.elim (List.find?_eq_none.mp hfb v0 hv0B he0)
      | some v =>
        have hvB : v ∈ B := List.mem_of_find?_eq_some hfb
        have hvE : M.edge y v = true := List.find?_some (p := fun z => M.edge y z) hfb
        have hvy : v ≠ y := fun h => hyNotB (h ▸ hvB)
        have hσy : σ' y = v := by simp [σ', target, ho, hfb]
        rw [hσy]
        refine ⟨hvE, List.mem_cons_of_mem y hvB, ?_⟩
        by_cases hvx : v = x
        · exact Or.inl hvx
        · right; simp only [rank', ↓reduceIte, hvy]; exact hb.bounded v hvB hvx
    · have huy : u ≠ y := fun h => hyNotB (h ▸ huB)
      obtain ⟨he, hσB, hst⟩ := hb.odd_move u huB hux hne ho
      have hσy : σ u ≠ y := fun h => hyNotB (h ▸ hσB)
      simp only [σ', huy, ↓reduceIte]
      refine ⟨he, List.mem_cons_of_mem y hσB, ?_⟩
      rcases hst with h1 | h2
      · exact Or.inl h1
      · right; simp only [rank', huy, hσy, ↓reduceIte]; exact h2
  · intro u hu hux hne ho v hvS hvE
    rcases List.mem_cons.mp hu with huy | huB
    · subst u
      have hno : M.owner y ≠ true := by rw [ho]; decide
      rw [ite_eq_right hno] at hyForce
      have hvB : v ∈ B := hyForce v hvS hvE
      have hvy : v ≠ y := fun h => hyNotB (h ▸ hvB)
      refine ⟨List.mem_cons_of_mem y hvB, ?_⟩
      by_cases hvx : v = x
      · exact Or.inl hvx
      · right; simp only [rank', ↓reduceIte, hvy]; exact hb.bounded v hvB hvx
    · have huy : u ≠ y := fun h => hyNotB (h ▸ huB)
      obtain ⟨hvB, hst⟩ := hb.even_closed u huB hux hne ho v hvS hvE
      have hvy : v ≠ y := fun h => hyNotB (h ▸ hvB)
      refine ⟨List.mem_cons_of_mem y hvB, ?_⟩
      rcases hst with h1 | h2
      · exact Or.inl h1
      · right; simp only [rank', huy, hvy, ↓reduceIte]; exact h2

private def oddAttrApex {I O : PortSig} (M : OpenParitySys I O) (S : List (Node I O M.k))
    (ndS : S.Nodup) (x : Node I O M.k) :
    (fuel : Nat) →
    (B : List (Node I O M.k)) → (σ : Node I O M.k → Node I O M.k) →
    (rank : Node I O M.k → Nat) → (bound : Nat) →
    OddApexBasin M S x B σ rank bound → S.length ≤ B.length + fuel →
    { r : List (Node I O M.k) × (Node I O M.k → Node I O M.k) × (Node I O M.k → Nat) × Nat //
      OddApexBasin M S x r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
      (∀ u ∈ listDiff S r.1, u.isExit = false → M.owner u = true → ∀ v ∈ r.1, M.edge u v = false) }
  | 0, B, σ, rank, bound, hb, hf => by
    match hfind : S.find? (oddDraws M S B) with
    | none => exact ⟨(B, σ, rank, bound), hb, oddAttr_stop hfind⟩
    | some y =>
      have hyS : y ∈ S := List.mem_of_find?_eq_some hfind
      have hyNotB : y ∉ B := (of_decide_eq_true (List.find?_some (p := oddDraws M S B) hfind)).1
      have hlen := (List.nodup_cons.mpr ⟨hyNotB, hb.nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hyS, hb.sub⟩)
      exact False.elim (by simp only [List.length_cons] at hlen; omega)
  | f + 1, B, σ, rank, bound, hb, hf => by
    match hfind : S.find? (oddDraws M S B) with
    | none => exact ⟨(B, σ, rank, bound), hb, oddAttr_stop hfind⟩
    | some y =>
      let target : Node I O M.k :=
        if M.owner y = true then (B.find? fun v => M.edge y v).getD y else y
      exact oddAttrApex M S ndS x f (y :: B)
        (fun u => if u = y then target else σ u)
        (fun u => if u = y then bound else rank u)
        (bound + 1) (oddAttrApex_step hb hfind) (by simp only [List.length_cons]; omega)

/-- Find a maximum-priority node in a nonempty list `S`. -/
private def greatestNode {I O : PortSig} (M : OpenParitySys I O) (S : List (Node I O M.k))
    (ne : S ≠ []) : { x : Node I O M.k // x ∈ S ∧ ∀ y ∈ S, M.prio y ≤ M.prio x } := by
  match S with
  | [] => contradiction
  | x :: xs =>
    match hxs : xs with
    | [] => exact ⟨x, by simp⟩
    | y :: ys =>
      let a := greatestNode M (y :: ys) (by simp)
      by_cases h : M.prio a.val ≤ M.prio x
      · refine ⟨x, List.mem_cons_self, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact Nat.le_refl _
        · exact Nat.le_trans (a.property.2 v hv') h
      · refine ⟨a.val, List.mem_cons_of_mem x a.property.1, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · omega
        · exact a.property.2 v hv'
termination_by S.length

/-- Assemble a full Even dominion `S` when `x` is an even max-priority apex with basin `B`
and every vertex in `S \ B` is certified by `U = S \ B` (i.e. Odd wins nothing in `S \ B`). -/
private theorem closeEvenApex {I O : PortSig} {M : OpenParitySys I O}
    {S B U : List (Node I O M.k)} {x : Node I O M.k}
    {σB σU : Node I O M.k → Node I O M.k}
    {rankB rankU : Node I O M.k → Nat} {boundB boundU : Nat}
    (ndS : S.Nodup)
    (hmax : ∀ y ∈ S, M.prio y ≤ M.prio x)
    (heven : M.prio x % 2 = 0)
    (hxMove : M.owner x = false → ∃ v ∈ S, M.edge x v = true)
    (hb : ApexBasin M S x B σB rankB boundB)
    (hU : OpenDom M (listDiff S B) U σU rankU boundU)
    (hUall : ∀ u ∈ listDiff S B, u ∈ U) :
    let top := boundB + boundU
    let xTarget := if M.owner x = false then (S.find? fun v => M.edge x v).getD x else x
    OpenDom M S S
      (fun u => if u = x then xTarget else if u ∈ B then σB u else σU u)
      (fun u => if u = x then top else if u ∈ B then rankB u else rankU u + boundB)
      (top + 1) := by
  let top := boundB + boundU
  let xTarget := if M.owner x = false then (S.find? fun v => M.edge x v).getD x else x
  let σ' := fun u => if u = x then xTarget else if u ∈ B then σB u else σU u
  let rank' := fun u => if u = x then top else if u ∈ B then rankB u else rankU u + boundB
  change OpenDom M S S σ' rank' (top + 1)
  have hUdisj : ∀ u ∈ U, u ∉ B := fun u hu => (mem_listDiff.mp (hU.sub hu)).2
  have hUneqX : ∀ u ∈ U, u ≠ x := fun u hu h => hUdisj u hu (h ▸ hb.xMem)
  have hboundAll : ∀ u ∈ S, u ≠ x → rank' u < top := by
    intro u hu hux
    simp only [rank', hux, ↓reduceIte]
    by_cases huB : u ∈ B
    · simp only [huB, ↓reduceIte]; have := hb.bounded u huB hux; omega
    · simp only [huB, ↓reduceIte]
      have huU : u ∈ U := hUall u (mem_listDiff.mpr ⟨hu, huB⟩)
      have := hU.bounded u huU; omega
  have hstepToX : ∀ u ∈ S, OpenStep M S rank' u x := by
    intro u hu
    right
    have hle : rank' u ≤ rank' x := by
      by_cases hux : u = x
      · subst u; exact Nat.le_refl _
      · have hlt := hboundAll u hu hux
        have hrx : rank' x = top := by simp [rank']
        omega
    exact ⟨hle, heven, fun w hw _ _ => hmax w hw⟩
  have hstepFromX : ∀ v ∈ S, OpenStep M S rank' x v := by
    intro v hv
    by_cases hvx : v = x
    · subst v; exact Or.inr ⟨Nat.le_refl _, heven, fun w hw _ _ => hmax w hw⟩
    · left
      have hlt := hboundAll v hv hvx
      have hrx : rank' x = top := by simp [rank']
      omega
  refine ⟨ndS, fun _ h => h, ?_, ?_, ?_⟩
  · intro u hu
    by_cases hux : u = x
    · subst u; simp [rank', top]
    · have := hboundAll u hu hux; omega
  · intro u hu hne ho
    by_cases hux : u = x
    · subst u
      obtain ⟨v0, hv0S, he0⟩ := hxMove ho
      cases hf : S.find? (fun v => M.edge x v) with
      | none => exact False.elim (List.find?_eq_none.mp hf v0 hv0S he0)
      | some v =>
        have hvS := List.mem_of_find?_eq_some hf
        have hvE := List.find?_some (p := fun z => M.edge x z) hf
        have hσx : σ' x = v := by simp [σ', xTarget, ho, hf]
        rw [hσx]
        exact ⟨hvE, hvS, hstepFromX v hvS⟩
    · by_cases huB : u ∈ B
      · obtain ⟨he, hσB, hst⟩ := hb.even_move u huB hux hne ho
        have hσu : σ' u = σB u := by simp [σ', hux, huB]
        rw [hσu]
        refine ⟨he, hb.sub hσB, ?_⟩
        by_cases hσx : σB u = x
        · rw [hσx]; exact hstepToX u hu
        · rcases hst with h1 | h2
          · exact absurd h1 hσx
          · left; simp only [rank', hux, huB, hσx, hσB, ↓reduceIte]; exact h2
      · have huU : u ∈ U := hUall u (mem_listDiff.mpr ⟨hu, huB⟩)
        obtain ⟨he, hσU, hst⟩ := hU.even_move u huU hne ho
        have hσu : σ' u = σU u := by simp [σ', hux, huB]
        rw [hσu]
        refine ⟨he, (mem_listDiff.mp (hU.sub hσU)).1, ?_⟩
        have hσNotB : σU u ∉ B := hUdisj _ hσU
        have hσNotX : σU u ≠ x := hUneqX _ hσU
        unfold OpenStep
        simp only [rank', hux, huB, hσNotX, hσNotB, ↓reduceIte]
        rcases hst with hlt | ⟨hle, hev, hmx⟩
        · exact Or.inl (by omega)
        · refine Or.inr ⟨by omega, hev, fun w hw hw1 hw2 => ?_⟩
          by_cases hwx : w = x
          · exfalso; subst w; simp only [↓reduceIte] at hw2
            have := hU.bounded (σU u) hσU; omega
          · by_cases hwB : w ∈ B
            · exfalso; simp only [hwx, hwB, ↓reduceIte] at hw1
              have := hb.bounded w hwB hwx; omega
            · have hwU : w ∈ U := hUall w (mem_listDiff.mpr ⟨hw, hwB⟩)
              simp only [hwx, hwB, ↓reduceIte] at hw1 hw2
              exact hmx w hwU (by omega) (by omega)
  · intro u hu hne ho v hvS hvE
    refine ⟨hvS, ?_⟩
    by_cases hux : u = x
    · subst u; exact hstepFromX v hvS
    · by_cases huB : u ∈ B
      · obtain ⟨hvB, hst⟩ := hb.odd_closed u huB hux hne ho v hvS hvE
        by_cases hvx : v = x
        · subst v; exact hstepToX u hu
        · rcases hst with h1 | h2
          · exact absurd h1 hvx
          · left; simp only [rank', hux, huB, hvx, hvB, ↓reduceIte]; exact h2
      · by_cases hvx : v = x
        · subst v; exact hstepToX u hu
        · by_cases hvB : v ∈ B
          · left
            simp only [rank', hux, huB, hvx, hvB, ↓reduceIte]
            have := hb.bounded v hvB hvx; omega
          · have huU : u ∈ U := hUall u (mem_listDiff.mpr ⟨hu, huB⟩)
            obtain ⟨hvU, hst⟩ := hU.odd_closed u huU hne ho v (mem_listDiff.mpr ⟨hvS, hvB⟩) hvE
            unfold OpenStep
            simp only [rank', hux, huB, hvx, hvB, ↓reduceIte]
            rcases hst with hlt | ⟨hle, hev, hmx⟩
            · exact Or.inl (by omega)
            · refine Or.inr ⟨by omega, hev, fun w hw hw1 hw2 => ?_⟩
              by_cases hwx : w = x
              · exfalso; subst hwx; simp only [↓reduceIte] at hw2
                have := hU.bounded v hvU; omega
              · by_cases hwB : w ∈ B
                · exfalso; simp only [hwx, hwB, ↓reduceIte] at hw1
                  have := hb.bounded w hwB hwx; omega
                · have hwU : w ∈ U := hUall w (mem_listDiff.mpr ⟨hw, hwB⟩)
                  simp only [hwx, hwB, ↓reduceIte] at hw1 hw2
                  exact hmx w hwU (by omega) (by omega)

/-- Symmetric assembly of a full Odd dominion `S` around odd max-priority apex `x ∈ S`. -/
private theorem closeOddApex {I O : PortSig} {M : OpenParitySys I O}
    {S B U : List (Node I O M.k)} {x : Node I O M.k}
    {σB σU : Node I O M.k → Node I O M.k}
    {rankB rankU : Node I O M.k → Nat} {boundB boundU : Nat}
    (ndS : S.Nodup)
    (hmax : ∀ y ∈ S, M.prio y ≤ M.prio x)
    (hodd : M.prio x % 2 = 1)
    (hxMove : M.owner x = true → ∃ v ∈ S, M.edge x v = true)
    (hb : OddApexBasin M S x B σB rankB boundB)
    (hU : OddDom M (listDiff S B) U σU rankU boundU)
    (hUall : ∀ u ∈ listDiff S B, u ∈ U) :
    let top := boundB + boundU
    let xTarget := if M.owner x = true then (S.find? fun v => M.edge x v).getD x else x
    OddDom M S S
      (fun u => if u = x then xTarget else if u ∈ B then σB u else σU u)
      (fun u => if u = x then top else if u ∈ B then rankB u else rankU u + boundB)
      (top + 1) := by
  let top := boundB + boundU
  let xTarget := if M.owner x = true then (S.find? fun v => M.edge x v).getD x else x
  let σ' := fun u => if u = x then xTarget else if u ∈ B then σB u else σU u
  let rank' := fun u => if u = x then top else if u ∈ B then rankB u else rankU u + boundB
  change OddDom M S S σ' rank' (top + 1)
  have hUdisj : ∀ u ∈ U, u ∉ B := fun u hu => (mem_listDiff.mp (hU.sub hu)).2
  have hUneqX : ∀ u ∈ U, u ≠ x := fun u hu h => hUdisj u hu (h ▸ hb.xMem)
  have hboundAll : ∀ u ∈ S, u ≠ x → rank' u < top := by
    intro u hu hux
    simp only [rank', hux, ↓reduceIte]
    by_cases huB : u ∈ B
    · simp only [huB, ↓reduceIte]; have := hb.bounded u huB hux; omega
    · simp only [huB, ↓reduceIte]
      have huU : u ∈ U := hUall u (mem_listDiff.mpr ⟨hu, huB⟩)
      have := hU.bounded u huU; omega
  have hstepToX : ∀ u ∈ S, OddOpenStep M S rank' u x := by
    intro u hu
    right
    have hle : rank' u ≤ rank' x := by
      by_cases hux : u = x
      · subst u; exact Nat.le_refl _
      · have hlt := hboundAll u hu hux
        have hrx : rank' x = top := by simp [rank']
        omega
    exact ⟨hle, hodd, fun w hw _ _ => hmax w hw⟩
  have hstepFromX : ∀ v ∈ S, OddOpenStep M S rank' x v := by
    intro v hv
    by_cases hvx : v = x
    · subst v; exact Or.inr ⟨Nat.le_refl _, hodd, fun w hw _ _ => hmax w hw⟩
    · left
      have hlt := hboundAll v hv hvx
      have hrx : rank' x = top := by simp [rank']
      omega
  refine ⟨ndS, fun _ h => h, ?_, ?_, ?_⟩
  · intro u hu
    by_cases hux : u = x
    · subst u; simp [rank', top]
    · have := hboundAll u hu hux; omega
  · intro u hu hne ho
    by_cases hux : u = x
    · subst u
      obtain ⟨v0, hv0S, he0⟩ := hxMove ho
      cases hf : S.find? (fun v => M.edge x v) with
      | none => exact False.elim (List.find?_eq_none.mp hf v0 hv0S he0)
      | some v =>
        have hvS := List.mem_of_find?_eq_some hf
        have hvE := List.find?_some (p := fun z => M.edge x z) hf
        have hσx : σ' x = v := by simp [σ', xTarget, ho, hf]
        rw [hσx]
        exact ⟨hvE, hvS, hstepFromX v hvS⟩
    · by_cases huB : u ∈ B
      · obtain ⟨he, hσB, hst⟩ := hb.odd_move u huB hux hne ho
        have hσu : σ' u = σB u := by simp [σ', hux, huB]
        rw [hσu]
        refine ⟨he, hb.sub hσB, ?_⟩
        by_cases hσx : σB u = x
        · rw [hσx]; exact hstepToX u hu
        · rcases hst with h1 | h2
          · exact absurd h1 hσx
          · left; simp only [rank', hux, huB, hσx, hσB, ↓reduceIte]; exact h2
      · have huU : u ∈ U := hUall u (mem_listDiff.mpr ⟨hu, huB⟩)
        obtain ⟨he, hσU, hst⟩ := hU.odd_move u huU hne ho
        have hσu : σ' u = σU u := by simp [σ', hux, huB]
        rw [hσu]
        refine ⟨he, (mem_listDiff.mp (hU.sub hσU)).1, ?_⟩
        have hσNotB : σU u ∉ B := hUdisj _ hσU
        have hσNotX : σU u ≠ x := hUneqX _ hσU
        unfold OddOpenStep
        simp only [rank', hux, huB, hσNotX, hσNotB, ↓reduceIte]
        rcases hst with hlt | ⟨hle, hoddU, hmx⟩
        · exact Or.inl (by omega)
        · refine Or.inr ⟨by omega, hoddU, fun w hw hw1 hw2 => ?_⟩
          by_cases hwx : w = x
          · exfalso; subst w; simp only [↓reduceIte] at hw2
            have := hU.bounded (σU u) hσU; omega
          · by_cases hwB : w ∈ B
            · exfalso; simp only [hwx, hwB, ↓reduceIte] at hw1
              have := hb.bounded w hwB hwx; omega
            · have hwU : w ∈ U := hUall w (mem_listDiff.mpr ⟨hw, hwB⟩)
              simp only [hwx, hwB, ↓reduceIte] at hw1 hw2
              exact hmx w hwU (by omega) (by omega)
  · intro u hu hne ho v hvS hvE
    refine ⟨hvS, ?_⟩
    by_cases hux : u = x
    · subst u; exact hstepFromX v hvS
    · by_cases huB : u ∈ B
      · obtain ⟨hvB, hst⟩ := hb.even_closed u huB hux hne ho v hvS hvE
        by_cases hvx : v = x
        · subst v; exact hstepToX u hu
        · rcases hst with h1 | h2
          · exact absurd h1 hvx
          · left; simp only [rank', hux, huB, hvx, hvB, ↓reduceIte]; exact h2
      · by_cases hvx : v = x
        · subst v; exact hstepToX u hu
        · by_cases hvB : v ∈ B
          · left
            simp only [rank', hux, huB, hvx, hvB, ↓reduceIte]
            have := hb.bounded v hvB hvx; omega
          · have huU : u ∈ U := hUall u (mem_listDiff.mpr ⟨hu, huB⟩)
            obtain ⟨hvU, hst⟩ := hU.even_closed u huU hne ho v (mem_listDiff.mpr ⟨hvS, hvB⟩) hvE
            unfold OddOpenStep
            simp only [rank', hux, huB, hvx, hvB, ↓reduceIte]
            rcases hst with hlt | ⟨hle, hoddU, hmx⟩
            · exact Or.inl (by omega)
            · refine Or.inr ⟨by omega, hoddU, fun w hw hw1 hw2 => ?_⟩
              by_cases hwx : w = x
              · exfalso; subst hwx; simp only [↓reduceIte] at hw2
                have := hU.bounded v hvU; omega
              · by_cases hwB : w ∈ B
                · exfalso; simp only [hwx, hwB, ↓reduceIte] at hw1
                  have := hb.bounded w hwB hwx; omega
                · have hwU : w ∈ U := hUall w (mem_listDiff.mpr ⟨hw, hwB⟩)
                  simp only [hwx, hwB, ↓reduceIte] at hw1 hw2
                  exact hmx w hwU (by omega) (by omega)

/-- Exact two-sided partition of a non-exit sub-game `S` into a certified Even dominion `W`
and a certified Odd dominion `V` (`W ⊔ V = S`). -/
private structure BothDom {I O : PortSig} (M : OpenParitySys I O) (S : List (Node I O M.k)) where
  W : List (Node I O M.k)
  V : List (Node I O M.k)
  σE : Node I O M.k → Node I O M.k
  rankE : Node I O M.k → Nat
  boundE : Nat
  σO : Node I O M.k → Node I O M.k
  rankO : Node I O M.k → Nat
  boundO : Nat
  evenDom : OpenDom M S W σE rankE boundE
  oddDom : OddDom M S V σO rankO boundO
  disj : ∀ u, u ∈ W → u ∉ V
  cover : ∀ u, u ∈ S → u ∈ W ∨ u ∈ V

private def bothEmpty {I O : PortSig} (M : OpenParitySys I O) (S : List (Node I O M.k))
    (hS : S = []) : BothDom M S where
  W := []
  V := []
  σE := id
  rankE := fun _ => 0
  boundE := 0
  σO := id
  rankO := fun _ => 0
  boundO := 0
  evenDom := ⟨List.nodup_nil, fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => (by cases h), fun _ h => (by cases h)⟩
  oddDom := ⟨List.nodup_nil, fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => (by cases h), fun _ h => (by cases h)⟩
  disj := fun _ h => (by cases h)
  cover := fun _ h => by rw [hS] at h; cases h

private theorem evenSink_dom {I O : PortSig} {M : OpenParitySys I O}
    {S : List (Node I O M.k)} {x : Node I O M.k} (hxS : x ∈ S)
    (ho : M.owner x = true) (hdead : (S.any fun v => M.edge x v) ≠ true) :
    OpenDom M S [x] id (fun _ => 0) 1 := by
  refine ⟨by simp, fun _ hu => by rw [List.mem_singleton.mp hu]; exact hxS,
    fun _ _ => Nat.zero_lt_one, ?_, ?_⟩
  · intro u hu _ hoF; rw [List.mem_singleton.mp hu] at hoF; rw [ho] at hoF; cases hoF
  · intro u hu _ _ v hvS hvE
    rw [List.mem_singleton.mp hu] at hvE
    exact False.elim (hdead (List.any_eq_true.mpr ⟨v, hvS, hvE⟩))

private theorem oddSink_dom {I O : PortSig} {M : OpenParitySys I O}
    {S : List (Node I O M.k)} {x : Node I O M.k} (hxS : x ∈ S)
    (ho : M.owner x ≠ true) (hdead : (S.any fun v => M.edge x v) ≠ true) :
    OddDom M S [x] id (fun _ => 0) 1 := by
  refine ⟨by simp, fun _ hu => by rw [List.mem_singleton.mp hu]; exact hxS,
    fun _ _ => Nat.zero_lt_one, ?_, ?_⟩
  · intro u hu _ hoT; rw [List.mem_singleton.mp hu] at hoT; exact absurd hoT ho
  · intro u hu _ _ v hvS hvE
    rw [List.mem_singleton.mp hu] at hvE
    exact False.elim (hdead (List.any_eq_true.mpr ⟨v, hvS, hvE⟩))

private theorem apexBasin_singleton {I O : PortSig} {M : OpenParitySys I O}
    {S : List (Node I O M.k)} {x : Node I O M.k} (hxS : x ∈ S) :
    ApexBasin M S x [x] id (fun _ => 0) 0 :=
  ⟨by simp, fun _ hu => by rw [List.mem_singleton.mp hu]; exact hxS,
    List.mem_cons_self, fun _ hu hux => absurd (List.mem_singleton.mp hu) hux,
    fun _ hu hux => absurd (List.mem_singleton.mp hu) hux,
    fun _ hu hux => absurd (List.mem_singleton.mp hu) hux⟩

private theorem oddApexBasin_singleton {I O : PortSig} {M : OpenParitySys I O}
    {S : List (Node I O M.k)} {x : Node I O M.k} (hxS : x ∈ S) :
    OddApexBasin M S x [x] id (fun _ => 0) 0 :=
  ⟨by simp, fun _ hu => by rw [List.mem_singleton.mp hu]; exact hxS,
    List.mem_cons_self, fun _ hu hux => absurd (List.mem_singleton.mp hu) hux,
    fun _ hu hux => absurd (List.mem_singleton.mp hu) hux,
    fun _ hu hux => absurd (List.mem_singleton.mp hu) hux⟩

private def bothCloseEvenApex {I O : PortSig} {M : OpenParitySys I O}
    {S B : List (Node I O M.k)} {x : Node I O M.k}
    {σB : Node I O M.k → Node I O M.k} {rankB : Node I O M.k → Nat} {boundB : Nat}
    (ndS : S.Nodup) (hmax : ∀ y ∈ S, M.prio y ≤ M.prio x)
    (heven : M.prio x % 2 = 0)
    (hxMove : M.owner x = false → ∃ v ∈ S, M.edge x v = true)
    (hb : ApexBasin M S x B σB rankB boundB)
    (r1 : BothDom M (listDiff S B)) (hV1 : r1.V = []) : BothDom M S :=
  let top := boundB + r1.boundE
  let xTarget := if M.owner x = false then (S.find? fun v => M.edge x v).getD x else x
  { W := S
    V := []
    σE := fun u => if u = x then xTarget else if u ∈ B then σB u else r1.σE u
    rankE := fun u => if u = x then top else if u ∈ B then rankB u else r1.rankE u + boundB
    boundE := top + 1
    σO := id
    rankO := fun _ => 0
    boundO := 0
    evenDom := closeEvenApex ndS hmax heven hxMove hb r1.evenDom (fun u hu => by
      rcases r1.cover u hu with hw | hv
      · exact hw
      · rw [hV1] at hv; cases hv)
    oddDom := ⟨List.nodup_nil, fun _ h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h), fun _ h => (by cases h)⟩
    disj := fun _ _ h => (by cases h)
    cover := fun _ h => Or.inl h }

private def bothCloseOddApex {I O : PortSig} {M : OpenParitySys I O}
    {S B : List (Node I O M.k)} {x : Node I O M.k}
    {σB : Node I O M.k → Node I O M.k} {rankB : Node I O M.k → Nat} {boundB : Nat}
    (ndS : S.Nodup) (hmax : ∀ y ∈ S, M.prio y ≤ M.prio x)
    (hodd : M.prio x % 2 = 1)
    (hxMove : M.owner x = true → ∃ v ∈ S, M.edge x v = true)
    (hb : OddApexBasin M S x B σB rankB boundB)
    (r1 : BothDom M (listDiff S B)) (hW1 : r1.W = []) : BothDom M S :=
  let top := boundB + r1.boundO
  let xTarget := if M.owner x = true then (S.find? fun v => M.edge x v).getD x else x
  { W := []
    V := S
    σE := id
    rankE := fun _ => 0
    boundE := 0
    σO := fun u => if u = x then xTarget else if u ∈ B then σB u else r1.σO u
    rankO := fun u => if u = x then top else if u ∈ B then rankB u else r1.rankO u + boundB
    boundO := top + 1
    evenDom := ⟨List.nodup_nil, fun _ h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h), fun _ h => (by cases h)⟩
    oddDom := closeOddApex ndS hmax hodd hxMove hb r1.oddDom (fun u hu => by
      rcases r1.cover u hu with hw | hv
      · rw [hW1] at hw; cases hw
      · exact hv)
    disj := fun _ h => (by cases h)
    cover := fun _ h => Or.inr h }

private def bothPasteEven {I O : PortSig} {M : OpenParitySys I O}
    {S B : List (Node I O M.k)}
    {σB : Node I O M.k → Node I O M.k} {rankB : Node I O M.k → Nat} {boundB : Nat}
    (hB : OpenDom M S B σB rankB boundB)
    (hstop : ∀ u ∈ listDiff S B, u.isExit = false → M.owner u = false → ∀ v ∈ B, M.edge u v = false)
    (r : BothDom M (listDiff S B)) : BothDom M S where
  W := B ++ r.W
  V := r.V
  σE := fun u => if u ∈ B then σB u else r.σE u
  rankE := fun u => if u ∈ B then rankB u else r.rankE u + boundB
  boundE := boundB + r.boundE
  σO := r.σO
  rankO := r.rankO
  boundO := r.boundO
  evenDom := pasteOpenDom hB r.evenDom
  oddDom := liftOddPastEvenAttr hstop r.oddDom
  disj := fun u hu hv => by
    rcases List.mem_append.mp hu with h1 | h2
    · exact (mem_listDiff.mp (r.oddDom.sub hv)).2 h1
    · exact r.disj u h2 hv
  cover := fun u hu => by
    by_cases h1 : u ∈ B
    · exact Or.inl (List.mem_append_left _ h1)
    · rcases r.cover u (mem_listDiff.mpr ⟨hu, h1⟩) with hw | hv
      · exact Or.inl (List.mem_append_right _ hw)
      · exact Or.inr hv

private def bothPasteOdd {I O : PortSig} {M : OpenParitySys I O}
    {S B : List (Node I O M.k)}
    {σB : Node I O M.k → Node I O M.k} {rankB : Node I O M.k → Nat} {boundB : Nat}
    (hB : OddDom M S B σB rankB boundB)
    (hstop : ∀ u ∈ listDiff S B, u.isExit = false → M.owner u = true → ∀ v ∈ B, M.edge u v = false)
    (r : BothDom M (listDiff S B)) : BothDom M S where
  W := r.W
  V := B ++ r.V
  σE := r.σE
  rankE := r.rankE
  boundE := r.boundE
  σO := fun u => if u ∈ B then σB u else r.σO u
  rankO := fun u => if u ∈ B then rankB u else r.rankO u + boundB
  boundO := boundB + r.boundO
  evenDom := liftPastOddAttr hstop r.evenDom
  oddDom := pasteOddDom hB r.oddDom
  disj := fun u hu hv => by
    rcases List.mem_append.mp hv with h1 | h2
    · exact (mem_listDiff.mp (r.evenDom.sub hu)).2 h1
    · exact r.disj u hu h2
  cover := fun u hu => by
    by_cases h1 : u ∈ B
    · exact Or.inr (List.mem_append_left _ h1)
    · rcases r.cover u (mem_listDiff.mpr ⟨hu, h1⟩) with hw | hv
      · exact Or.inl hw
      · exact Or.inr (List.mem_append_right _ hv)

private theorem listDiff_le_pred {α : Type} [DecidableEq α] {S B : List α} {f : Nat}
    (nd : S.Nodup) (sub : B ⊆ S) (ne : B ≠ []) (hf : S.length ≤ f + 1) :
    (listDiff S B).length ≤ f :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (listDiff_shorter nd sub ne) hf)

/-- Symmetric two-sided certifying Zielonka solver on a non-exit sub-game `S`: returns an
exact partition `BothDom M S` with simultaneous kernel-verified Even dominion (`OpenDom`)
and Odd dominion (`OddDom`) certificates. Pure term mode + structural recursion on `fuel`. -/
private def zielonkaBoth {I O : PortSig} (M : OpenParitySys I O) :
    (fuel : Nat) → (S : List (Node I O M.k)) → S.Nodup → (∀ u ∈ S, u.isExit = false) →
    S.length ≤ fuel → BothDom M S
  | 0, S, _, _, hf => bothEmpty M S (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf))
  | f + 1, S, ndS, noExit, hf =>
    if hne : S = [] then bothEmpty M S hne
    else
      let gx := greatestNode M S hne
      let x := gx.val
      if hhas : (S.any fun v => M.edge x v) = true then
        if hpar : M.prio x % 2 = 0 then
          let hA := evenAttrApex M S ndS x S.length [x] id (fun _ => 0) 0
            (apexBasin_singleton gx.property.1) (Nat.le_add_left _ _)
          let S1 := listDiff S hA.val.1
          let r1 := zielonkaBoth M f S1 (ndS.filter _)
            (fun u hu => noExit u (mem_listDiff.mp hu).1)
            (listDiff_le_pred ndS hA.property.1.sub (List.ne_nil_of_mem hA.property.1.xMem) hf)
          if hV1 : r1.V = [] then
            bothCloseEvenApex ndS gx.property.2 hpar
              (fun _ => List.any_eq_true.mp hhas) hA.property.1 r1 hV1
          else
            let hOdd1 : OddDom M S r1.V r1.σO r1.rankO r1.boundO :=
              liftOddPastEvenAttr hA.property.2 r1.oddDom
            let aOdd := oddAttrDom M S ndS S.length r1.V r1.σO r1.rankO r1.boundO
              hOdd1 (Nat.le_add_left _ _)
            let hOddNe : aOdd.val.1 ≠ [] :=
              let ⟨_, hv⟩ := List.exists_mem_of_ne_nil r1.V hV1
              List.ne_nil_of_mem (aOdd.property.2.1 hv)
            let S2 := listDiff S aOdd.val.1
            let r2 := zielonkaBoth M f S2 (ndS.filter _)
              (fun u hu => noExit u (mem_listDiff.mp hu).1)
              (listDiff_le_pred ndS aOdd.property.1.sub hOddNe hf)
            bothPasteOdd aOdd.property.1 aOdd.property.2.2.2 r2
        else
          let hodd : M.prio x % 2 = 1 := by omega
          let hA := oddAttrApex M S ndS x S.length [x] id (fun _ => 0) 0
            (oddApexBasin_singleton gx.property.1) (Nat.le_add_left _ _)
          let S1 := listDiff S hA.val.1
          let r1 := zielonkaBoth M f S1 (ndS.filter _)
            (fun u hu => noExit u (mem_listDiff.mp hu).1)
            (listDiff_le_pred ndS hA.property.1.sub (List.ne_nil_of_mem hA.property.1.xMem) hf)
          if hW1 : r1.W = [] then
            bothCloseOddApex ndS gx.property.2 hodd
              (fun _ => List.any_eq_true.mp hhas) hA.property.1 r1 hW1
          else
            let hEven1 : OpenDom M S r1.W r1.σE r1.rankE r1.boundE :=
              liftPastOddAttr hA.property.2 r1.evenDom
            let aEven := evenAttrDom M S ndS S.length r1.W r1.σE r1.rankE r1.boundE
              hEven1 (Nat.le_add_left _ _)
            let hEvenNe : aEven.val.1 ≠ [] :=
              let ⟨_, hw⟩ := List.exists_mem_of_ne_nil r1.W hW1
              List.ne_nil_of_mem (aEven.property.2.1 hw)
            let S2 := listDiff S aEven.val.1
            let r2 := zielonkaBoth M f S2 (ndS.filter _)
              (fun u hu => noExit u (mem_listDiff.mp hu).1)
              (listDiff_le_pred ndS aEven.property.1.sub hEvenNe hf)
            bothPasteEven aEven.property.1 aEven.property.2.2.2 r2
      else
        if ho : M.owner x = true then
          let aEven := evenAttrDom M S ndS S.length [x] id (fun _ => 0) 1
            (evenSink_dom gx.property.1 ho hhas) (Nat.le_add_left _ _)
          let hEvenNe : aEven.val.1 ≠ [] :=
            List.ne_nil_of_mem (aEven.property.2.1 List.mem_cons_self)
          let S1 := listDiff S aEven.val.1
          let r1 := zielonkaBoth M f S1 (ndS.filter _)
            (fun u hu => noExit u (mem_listDiff.mp hu).1)
            (listDiff_le_pred ndS aEven.property.1.sub hEvenNe hf)
          bothPasteEven aEven.property.1 aEven.property.2.2.2 r1
        else
          let aOdd := oddAttrDom M S ndS S.length [x] id (fun _ => 0) 1
            (oddSink_dom gx.property.1 ho hhas) (Nat.le_add_left _ _)
          let hOddNe : aOdd.val.1 ≠ [] :=
            List.ne_nil_of_mem (aOdd.property.2.1 List.mem_cons_self)
          let S1 := listDiff S aOdd.val.1
          let r1 := zielonkaBoth M f S1 (ndS.filter _)
            (fun u hu => noExit u (mem_listDiff.mp hu).1)
            (listDiff_le_pred ndS aOdd.property.1.sub hOddNe hf)
          bothPasteOdd aOdd.property.1 aOdd.property.2.2.2 r1

/-- Total number of nodes (input + internal + output) of an open parity system `M`. -/
def sysNodeCount {I O : PortSig} (M : OpenParitySys I O) : Nat :=
  I.n + M.k + O.n

/-- Canonical flat indexing of all `I.n + M.k + O.n` nodes of an open system:
`[inp 0..I.n-1, mid 0..M.k-1, out 0..O.n-1]`. -/
def flatNode {I O : PortSig} {k : Nat} (idx : Fin (I.n + k + O.n)) : Node I O k :=
  if h1 : idx.val < I.n then .inp ⟨idx.val, h1⟩
  else if h2 : idx.val < I.n + k then .mid ⟨idx.val - I.n, by omega⟩
  else .out ⟨idx.val - (I.n + k), by omega⟩

/-- A kernel-verified **two-sided exact** module summary for `M : OpenParitySys I O` at exit
winning mask `maskOut`: carries the exact winning partition `W`, induced input winning mask
`maskIn`, Even winning strategy/rank (`OpenParityCert`), AND dual Odd winning strategy/rank
(`OddOpenParityCert`) certifying `W = false`. -/
structure ModuleSummary {I O : PortSig} (M : OpenParitySys I O) where
  maskOut : BitVec O.n
  maskIn : BitVec I.n
  W : Node I O M.k → Bool
  σ : Node I O M.k → Node I O M.k
  rank : Node I O M.k → Nat
  rankBound : Nat
  σOdd : Node I O M.k → Node I O M.k
  rankOdd : Node I O M.k → Nat
  oddRankBound : Nat
  cert : OpenParityCert M W σ rank
  oddCert : OddOpenParityCert M W σOdd rankOdd
  out_agree : ∀ o : Fin O.n, W (.out o) = maskOut.getLsbD o.val
  in_agree : ∀ i : Fin I.n, W (.inp i) = maskIn.getLsbD i.val
  bounded : ∀ u, W u = true → rank u < rankBound
  oddBounded : ∀ u, W u = false → rankOdd u < oddRankBound

/-- Cached template summary holding a pre-tabulated flat rank array `flatRanks` computed ONCE
per distinct `(templateId, outputMask)` solve, so `materializeChainRanksCounted` performs
genuine `O(1)` array reads per node instead of evaluating nested closures. -/
structure CachedTemplateSummary {I O : PortSig} (M : OpenParitySys I O) where
  summary : ModuleSummary M
  flatRanks : Array Nat
  flatRanks_eq : ∀ idx : Fin (sysNodeCount M),
    flatRanks[idx.val]? = some (summary.rank (flatNode idx))

def cacheModuleSummary {I O : PortSig} {M : OpenParitySys I O}
    (s : ModuleSummary M) : CachedTemplateSummary M where
  summary := s
  flatRanks := Array.ofFn fun idx : Fin (sysNodeCount M) => s.rank (flatNode idx)
  flatRanks_eq := fun idx => by
    simp only [Array.getElem?_ofFn, idx.isLt, ↓reduceDIte]

private def maskOfFn : (n : Nat) → (Fin n → Bool) → BitVec n
  | 0, _ => 0#0
  | n + 1, f => BitVec.cons (f ⟨n, Nat.lt_succ_self n⟩)
      (maskOfFn n fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem maskOfFn_getLsbD : ∀ (n : Nat) (f : Fin n → Bool) (i : Fin n),
    (maskOfFn n f).getLsbD i.val = f i
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    rw [maskOfFn, BitVec.getLsbD_cons]
    by_cases h : i.val = n
    · rw [ite_eq_left h]
      exact congrArg f (Fin.ext h.symm)
    · rw [ite_eq_right h]
      have hlt : i.val < n := by omega
      exact maskOfFn_getLsbD n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hlt⟩

private theorem filterMap_if_eq_map_filter {α β : Type} (p : α → Bool) (f : α → β) (l : List α) :
    l.filterMap (fun a => if p a then some (f a) else none) = (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> simp [hp, ih]

/-- Exact two-sided certifying open-module parity solver: given any `M : OpenParitySys I O`
and any exit winning mask `maskOut : BitVec O.n`, computes the exact winning partition and
returns a kernel-verified `ModuleSummary M` carrying BOTH `OpenParityCert` (`W = true`) and
`OddOpenParityCert` (`W = false`). -/
def solveOpenModule {I O : PortSig} (M : OpenParitySys I O) (maskOut : BitVec O.n) :
    ModuleSummary M := by
  let S := allNodes I O M.k
  have ndS : S.Nodup := allNodes_nodup I O M.k
  let winExits : List (Node I O M.k) :=
    (List.finRange O.n).filterMap fun o => if maskOut.getLsbD o.val then some (.out o) else none
  let loseExits : List (Node I O M.k) :=
    (List.finRange O.n).filterMap fun o => if !(maskOut.getLsbD o.val) then some (.out o) else none
  have hWinMem : ∀ u, u ∈ winExits ↔ ∃ o : Fin O.n, u = .out o ∧ maskOut.getLsbD o.val = true := by
    intro u; simp only [winExits, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨o, ho⟩
      split at ho
      · exact ⟨o, (Option.some.inj ho).symm, by assumption⟩
      · cases ho
    · rintro ⟨o, rfl, hm⟩; exact ⟨o, by simp only [hm, ↓reduceIte]⟩
  have hLoseMem : ∀ u, u ∈ loseExits ↔ ∃ o : Fin O.n, u = .out o ∧ maskOut.getLsbD o.val = false := by
    intro u; simp only [loseExits, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨o, ho⟩
      split at ho
      · rename_i hm; simp only [Bool.not_eq_true'] at hm; exact ⟨o, (Option.some.inj ho).symm, hm⟩
      · cases ho
    · rintro ⟨o, rfl, hm⟩; exact ⟨o, by simp only [hm, Bool.not_false, ↓reduceIte]⟩
  have hWinNd : winExits.Nodup := by
    have hnd := (List.nodup_finRange O.n).filter (fun o => maskOut.getLsbD o.val)
    rw [show winExits = ((List.finRange O.n).filter fun o => maskOut.getLsbD o.val).map Node.out from
      filterMap_if_eq_map_filter (fun o => maskOut.getLsbD o.val) Node.out (List.finRange O.n)]
    exact nodup_map_inj (fun _ _ h => Node.out.inj h) hnd
  have hLoseNd : loseExits.Nodup := by
    have hnd := (List.nodup_finRange O.n).filter (fun o => !(maskOut.getLsbD o.val))
    rw [show loseExits = ((List.finRange O.n).filter fun o => !(maskOut.getLsbD o.val)).map Node.out from
      filterMap_if_eq_map_filter (fun o => !(maskOut.getLsbD o.val)) Node.out (List.finRange O.n)]
    exact nodup_map_inj (fun _ _ h => Node.out.inj h) hnd
  have hWinDom : OpenDom M S winExits id (fun _ => 0) 1 := by
    refine ⟨hWinNd, fun u _ => mem_allNodes u, fun _ _ => Nat.zero_lt_one, ?_, ?_⟩
    · intro u hu hne; obtain ⟨o, rfl, _⟩ := (hWinMem u).mp hu; cases hne
    · intro u hu hne; obtain ⟨o, rfl, _⟩ := (hWinMem u).mp hu; cases hne
  let aEven := evenAttrDom M S ndS S.length winExits id (fun _ => 0) 1 hWinDom (Nat.le_add_left _ _)
  let S1 := listDiff S aEven.val.1
  have hLoseSub : loseExits ⊆ S1 := by
    intro u hu
    obtain ⟨o, rfl, hmf⟩ := (hLoseMem u).mp hu
    refine mem_listDiff.mpr ⟨mem_allNodes (.out o), fun hin => ?_⟩
    by_cases hwin : Node.out o ∈ winExits
    · obtain ⟨o', heq, hmt⟩ := (hWinMem _).mp hwin
      cases Node.out.inj heq; rw [hmt] at hmf; cases hmf
    · have hne := aEven.property.2.2.1 (.out o) hin hwin
      cases hne
  have hLoseDom : OddDom M S1 loseExits id (fun _ => 0) 1 := by
    refine ⟨hLoseNd, hLoseSub, fun _ _ => Nat.zero_lt_one, ?_, ?_⟩
    · intro u hu hne; obtain ⟨o, rfl, _⟩ := (hLoseMem u).mp hu; cases hne
    · intro u hu hne; obtain ⟨o, rfl, _⟩ := (hLoseMem u).mp hu; cases hne
  let aOdd := oddAttrDom M S1 (ndS.filter _) S1.length loseExits id (fun _ => 0) 1 hLoseDom (Nat.le_add_left _ _)
  let S2 := listDiff S1 aOdd.val.1
  have hNoExit : ∀ u ∈ S2, u.isExit = false := by
    intro u hu
    cases u with
    | inp _ => rfl
    | mid _ => rfl
    | out o =>
      exfalso
      obtain ⟨hu1, huNotOdd⟩ := mem_listDiff.mp hu
      obtain ⟨_, huNotEven⟩ := mem_listDiff.mp hu1
      cases hm : maskOut.getLsbD o.val
      · exact huNotOdd (aOdd.property.2.1 ((hLoseMem _).mpr ⟨o, rfl, hm⟩))
      · exact huNotEven (aEven.property.2.1 ((hWinMem _).mpr ⟨o, rfl, hm⟩))
  let r2 := zielonkaBoth M S2.length S2 ((ndS.filter _).filter _) hNoExit (Nat.le_refl _)
  have hEvenS1 : OpenDom M S1 r2.W r2.σE r2.rankE r2.boundE :=
    liftPastOddAttr aOdd.property.2.2.2 r2.evenDom
  have hEvenFull := pasteOpenDom aEven.property.1 hEvenS1
  have hOddS1 := pasteOddDom aOdd.property.1 r2.oddDom
  have hOddFull := liftOddPastEvenAttr aEven.property.2.2.2 hOddS1
  let Wlist := aEven.val.1 ++ r2.W
  let Vlist := aOdd.val.1 ++ r2.V
  let Wfn : Node I O M.k → Bool := fun u => decide (u ∈ Wlist)
  let σfn : Node I O M.k → Node I O M.k :=
    fun u => if u ∈ aEven.val.1 then aEven.val.2.1 u else r2.σE u
  let rankfn : Node I O M.k → Nat :=
    fun u => if u ∈ aEven.val.1 then aEven.val.2.2.1 u else r2.rankE u + aEven.val.2.2.2
  let bound := aEven.val.2.2.2 + r2.boundE
  let σOfn : Node I O M.k → Node I O M.k :=
    fun u => if u ∈ aOdd.val.1 then aOdd.val.2.1 u else r2.σO u
  let rankOfn : Node I O M.k → Nat :=
    fun u => if u ∈ aOdd.val.1 then aOdd.val.2.2.1 u else r2.rankO u + aOdd.val.2.2.2
  let boundO := aOdd.val.2.2.2 + r2.boundO
  let maskIn : BitVec I.n := maskOfFn I.n fun i => Wfn (.inp i)
  have hPart : ∀ u, u ∈ Vlist ↔ u ∉ Wlist := by
    intro u
    constructor
    · intro hv hw
      rcases List.mem_append.mp hv with hvO | hv2
      · have hu1 := aOdd.property.1.sub hvO
        rcases List.mem_append.mp hw with hwE | hw2
        · exact (mem_listDiff.mp hu1).2 hwE
        · exact (mem_listDiff.mp (r2.evenDom.sub hw2)).2 hvO
      · have hu2 := r2.oddDom.sub hv2
        rcases List.mem_append.mp hw with hwE | hw2
        · exact (mem_listDiff.mp (mem_listDiff.mp hu2).1).2 hwE
        · exact r2.disj u hw2 hv2
    · intro hnotW
      have hnotE : u ∉ aEven.val.1 := fun h => hnotW (List.mem_append_left _ h)
      have hnotW2 : u ∉ r2.W := fun h => hnotW (List.mem_append_right _ h)
      have hu1 : u ∈ S1 := mem_listDiff.mpr ⟨mem_allNodes u, hnotE⟩
      by_cases huO : u ∈ aOdd.val.1
      · exact List.mem_append_left _ huO
      · have hu2 : u ∈ S2 := mem_listDiff.mpr ⟨hu1, huO⟩
        rcases r2.cover u hu2 with hw2 | hv2
        · exact absurd hw2 hnotW2
        · exact List.mem_append_right _ hv2
  have hWfalse : ∀ u, Wfn u = false ↔ u ∈ Vlist := fun u => by
    show decide (u ∈ Wlist) = false ↔ u ∈ Vlist
    rw [decide_eq_false_iff_not]
    exact (hPart u).symm
  have hStepConv : ∀ u v, OpenStep M Wlist rankfn u v → IntervalStep M Wfn rankfn u v := by
    intro u v hst
    rcases hst with hlt | ⟨hle, hev, hmx⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨hle, hev, fun w hw h1 h2 => hmx w (of_decide_eq_true hw) h1 h2⟩
  have hOddStepConv : ∀ u v, OddOpenStep M Vlist rankOfn u v → OddIntervalStep M Wfn rankOfn u v := by
    intro u v hst
    rcases hst with hlt | ⟨hle, hodd, hmx⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨hle, hodd, fun w hw h1 h2 => hmx w ((hWfalse w).mp hw) h1 h2⟩
  have hcert : OpenParityCert M Wfn σfn rankfn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hw hne ho
      obtain ⟨he, hσ, _⟩ := hEvenFull.even_move u (of_decide_eq_true hw) hne ho
      exact ⟨he, decide_eq_true hσ⟩
    · intro u v hw hne ho he
      exact decide_eq_true (hEvenFull.odd_closed u (of_decide_eq_true hw) hne ho v (mem_allNodes v) he).1
    · intro u hw hne ho
      exact hStepConv _ _ (hEvenFull.even_move u (of_decide_eq_true hw) hne ho).2.2
    · intro u v hw hne ho he
      exact hStepConv _ _ (hEvenFull.odd_closed u (of_decide_eq_true hw) hne ho v (mem_allNodes v) he).2
  have hoddCert : OddOpenParityCert M Wfn σOfn rankOfn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hw hne ho
      obtain ⟨he, hσ, _⟩ := hOddFull.odd_move u ((hWfalse u).mp hw) hne ho
      exact ⟨he, (hWfalse _).mpr hσ⟩
    · intro u v hw hne ho he
      exact (hWfalse v).mpr (hOddFull.even_closed u ((hWfalse u).mp hw) hne ho v (mem_allNodes v) he).1
    · intro u hw hne ho
      exact hOddStepConv _ _ (hOddFull.odd_move u ((hWfalse u).mp hw) hne ho).2.2
    · intro u v hw hne ho he
      exact hOddStepConv _ _ (hOddFull.even_closed u ((hWfalse u).mp hw) hne ho v (mem_allNodes v) he).2
  have hout : ∀ o : Fin O.n, Wfn (.out o) = maskOut.getLsbD o.val := by
    intro o
    cases hm : maskOut.getLsbD o.val
    · exact (hWfalse (.out o)).mpr (List.mem_append_left _ (aOdd.property.2.1 ((hLoseMem _).mpr ⟨o, rfl, hm⟩)))
    · exact decide_eq_true (List.mem_append_left _ (aEven.property.2.1 ((hWinMem _).mpr ⟨o, rfl, hm⟩)))
  have hin : ∀ i : Fin I.n, Wfn (.inp i) = maskIn.getLsbD i.val := fun i =>
    (maskOfFn_getLsbD I.n (fun j => Wfn (.inp j)) i).symm
  have hbd : ∀ u, Wfn u = true → rankfn u < bound :=
    fun u hw => hEvenFull.bounded u (of_decide_eq_true hw)
  have hbdO : ∀ u, Wfn u = false → rankOfn u < boundO :=
    fun u hw => hOddFull.bounded u ((hWfalse u).mp hw)
  exact ⟨maskOut, maskIn, Wfn, σfn, rankfn, bound, σOfn, rankOfn, boundO,
    hcert, hoddCert, hout, hin, hbd, hbdO⟩

/-! ### 2.2 Feed-Forward Template Chains, Memoized Backward Solving, and `O(n)` Pasting -/

/-- Right-associated horizontal composition of a sequence of template stages drawn from
`lib : Array (OpenParitySys I I)`, closed by terminal module `B : OpenParitySys I O`. -/
def chainHcomp {I O : PortSig} (lib : Array (OpenParitySys I I))
    (B : OpenParitySys I O) : List (Fin lib.size) → OpenParitySys I O
  | [] => B
  | tid :: rest => hcomp lib[tid.val] (chainHcomp lib B rest)

/-- Exact total node count of `chainHcomp lib B stages`: `O(k)` sum of stage sizes plus `B`. -/
def chainNodeCount {I O : PortSig} (lib : Array (OpenParitySys I I))
    (B : OpenParitySys I O) : List (Fin lib.size) → Nat
  | [] => I.n + B.k + O.n
  | tid :: rest => lib[tid.val].k + I.n + chainNodeCount lib B rest

theorem chainNodeCount_eq_sysNodeCount {I O : PortSig} (lib : Array (OpenParitySys I I))
    (B : OpenParitySys I O) (stages : List (Fin lib.size)) :
    chainNodeCount lib B stages = sysNodeCount (chainHcomp lib B stages) := by
  induction stages with
  | nil => rfl
  | cons tid rest ih =>
    simp only [chainNodeCount, chainHcomp, sysNodeCount, hcomp] at ih ⊢
    omega

/-- Clone-chain node count formula for `k` identical copies of `M : I ↛ I` closed by `B`. -/
theorem cloneChain_nodeCount {I O : PortSig} (M : OpenParitySys I I)
    (B : OpenParitySys I O) (k : Nat) :
    chainNodeCount #[M] B (List.replicate k ⟨0, Nat.zero_lt_one⟩) =
      k * (M.k + I.n) + (I.n + B.k + O.n) := by
  induction k with
  | zero => simp [chainNodeCount]
  | succ k ih =>
    simp only [List.replicate_succ, chainNodeCount, ih]
    have hm0 : (#[M])[0] = M := rfl
    rw [hm0]
    have : (k + 1) * (M.k + I.n) = M.k + I.n + k * (M.k + I.n) := by
      rw [Nat.succ_mul]; omega
    omega

/-- Memo table entry for template `tid` at an output mask, caching both the two-sided
`ModuleSummary` and its pre-tabulated `flatRanks` array (`O(1)` lookup during pasting!). -/
abbrev MemoSlot {I : PortSig} (lib : Array (OpenParitySys I I)) :=
  Option ((tid : Fin lib.size) × CachedTemplateSummary lib[tid.val])

/-- Flat `O(1)` memoization table indexed by `tid * 2^I.n + maskOut.toNat`. -/
abbrev SummaryMemo {I : PortSig} (lib : Array (OpenParitySys I I)) :=
  Array (MemoSlot lib)

def emptyMemo {I : PortSig} (lib : Array (OpenParitySys I I)) : SummaryMemo lib :=
  Array.replicate (lib.size * 2 ^ I.n) none

def memoSlotIdx {I : PortSig} {lib : Array (OpenParitySys I I)}
    (tid : Fin lib.size) (maskOut : BitVec I.n) : Nat :=
  tid.val * 2 ^ I.n + maskOut.toNat

private theorem memoSlotIdx_lt {I : PortSig} {lib : Array (OpenParitySys I I)}
    (tid : Fin lib.size) (maskOut : BitVec I.n) :
    memoSlotIdx tid maskOut < lib.size * 2 ^ I.n := by
  unfold memoSlotIdx
  have h1 : tid.val + 1 ≤ lib.size := tid.isLt
  have h2 : maskOut.toNat < 2 ^ I.n := maskOut.isLt
  have h3 : (tid.val + 1) * 2 ^ I.n ≤ lib.size * 2 ^ I.n := Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at h3
  omega

/-- Number of populated slots in a memo table (used to bound solver calls by `lib.size * 2^I.n`). -/
def filledSlots {I : PortSig} {lib : Array (OpenParitySys I I)} (memo : SummaryMemo lib) : Nat :=
  (memo.toList.filter Option.isSome).length

private theorem filledSlots_le_size {I : PortSig} {lib : Array (OpenParitySys I I)}
    (memo : SummaryMemo lib) : filledSlots memo ≤ memo.size := by
  unfold filledSlots
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

private theorem filledSlots_empty {I : PortSig} (lib : Array (OpenParitySys I I)) :
    filledSlots (emptyMemo lib) = 0 := by
  unfold filledSlots emptyMemo
  simp

private theorem list_filter_set_none_to_some {α : Type} (l : List (Option α)) (idx : Nat)
    (v : α) (hlt : idx < l.length) (hnone : l[idx] = none) :
    ((l.set idx (some v)).filter Option.isSome).length =
      (l.filter Option.isSome).length + 1 := by
  induction l generalizing idx with
  | nil => simp at hlt
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero] at hnone
      subst hnone
      simp [List.set]
    | succ idx =>
      simp only [List.getElem_cons_succ] at hnone
      simp only [List.set, List.filter_cons]
      have hrec := ih idx (by simpa using hlt) hnone
      cases x <;> simp [hrec] <;> omega

private theorem filledSlots_set_none_to_some {I : PortSig} {lib : Array (OpenParitySys I I)}
    (memo : SummaryMemo lib) (idx : Nat)
    (entry : (tid : Fin lib.size) × CachedTemplateSummary lib[tid.val])
    (hlt : idx < memo.size) (hnone : memo[idx] = none) :
    filledSlots (memo.setIfInBounds idx (some entry)) = filledSlots memo + 1 := by
  unfold filledSlots
  simp only [Array.setIfInBounds, hlt, ↓reduceDIte, Array.toList_set]
  exact list_filter_set_none_to_some memo.toList idx entry (by simpa using hlt) hnone

/-- Well-formedness of a memo table: every populated entry at slot `s` actually belongs to
slot `s = tid * 2^I.n + maskOut.toNat`. -/
def MemoWF {I : PortSig} (lib : Array (OpenParitySys I I)) (memo : SummaryMemo lib) : Prop :=
  memo.size = lib.size * 2 ^ I.n ∧
  ∀ (tid : Fin lib.size) (maskOut : BitVec I.n) (tid' : Fin lib.size)
    (c : CachedTemplateSummary lib[tid'.val]),
    memo[memoSlotIdx tid maskOut]? = some (some ⟨tid', c⟩) →
      tid' = tid ∧ c.summary.maskOut = maskOut

private theorem emptyMemo_wf {I : PortSig} (lib : Array (OpenParitySys I I)) :
    MemoWF lib (emptyMemo lib) := by
  refine ⟨by simp [emptyMemo], fun tid maskOut tid' c h => ?_⟩
  have hlt := memoSlotIdx_lt tid maskOut
  simp [emptyMemo, hlt] at h

/-- `O(1)` memoized lookup-or-solve of template `tid` at output mask `maskOut`.
Always reports `1` solve whenever `solveOpenModule` is invoked (even on non-`MemoWF` inputs). -/
def getOrSolveTemplate {I : PortSig} (lib : Array (OpenParitySys I I))
    (memo : SummaryMemo lib) (tid : Fin lib.size) (maskOut : BitVec I.n) :
    { r : CachedTemplateSummary lib[tid.val] × SummaryMemo lib × Nat //
      r.1.summary.maskOut = maskOut ∧
      (MemoWF lib memo →
        MemoWF lib r.2.1 ∧
        filledSlots r.2.1 = filledSlots memo + r.2.2 ∧
        r.2.2 ≤ 1) } := by
  let idx := memoSlotIdx tid maskOut
  match hget : memo[idx]? with
  | some (some ⟨tid', c⟩) =>
    if htid : tid' = tid then
      if hmask : c.summary.maskOut = maskOut then
        refine ⟨(htid ▸ c, memo, 0), ?_, fun hwf => ⟨hwf, (Nat.add_zero _).symm, Nat.zero_le 1⟩⟩
        cases htid; exact hmask
      else
        let c' := cacheModuleSummary (solveOpenModule lib[tid.val] maskOut)
        refine ⟨(c', memo, 1), rfl, fun hwf => ?_⟩
        exfalso; exact hmask (hwf.2 tid maskOut tid' c hget).2
    else
      let c' := cacheModuleSummary (solveOpenModule lib[tid.val] maskOut)
      refine ⟨(c', memo, 1), rfl, fun hwf => ?_⟩
      exfalso; exact htid (hwf.2 tid maskOut tid' c hget).1
  | some none =>
    let c' := cacheModuleSummary (solveOpenModule lib[tid.val] maskOut)
    let memo' := memo.setIfInBounds idx (some ⟨tid, c'⟩)
    refine ⟨(c', memo', 1), rfl, fun hwf => ?_⟩
    have hlt : idx < memo.size := by rw [hwf.1]; exact memoSlotIdx_lt tid maskOut
    have hnone : memo[idx] = none := by
      rw [Array.getElem?_eq_getElem hlt] at hget
      exact Option.some.inj hget
    refine ⟨⟨by simp only [memo', Array.size_setIfInBounds, hwf.1], ?_⟩,
      filledSlots_set_none_to_some memo idx ⟨tid, c'⟩ hlt hnone, Nat.le_refl 1⟩
    intro tid2 mask2 tid' c2 hget2
    by_cases heq : memoSlotIdx tid2 mask2 = idx
    · rw [heq, show memo' = memo.setIfInBounds idx (some ⟨tid, c'⟩) from rfl,
        Array.getElem?_setIfInBounds, ite_eq_left rfl, ite_eq_left hlt] at hget2
      cases hget2
      have heq' : tid2.val * 2 ^ I.n + mask2.toNat = tid.val * 2 ^ I.n + maskOut.toNat := heq
      have hpos : 0 < 2 ^ I.n := Nat.pow_pos (by omega)
      have hm1 : mask2.toNat < 2 ^ I.n := mask2.isLt
      have hm2 : maskOut.toNat < 2 ^ I.n := maskOut.isLt
      have hq : tid2.val = tid.val := by
        have h1 : (tid2.val * 2 ^ I.n + mask2.toNat) / 2 ^ I.n = tid2.val := by
          rw [Nat.mul_comm tid2.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt hm1, Nat.add_zero]
        have h2 : (tid.val * 2 ^ I.n + maskOut.toNat) / 2 ^ I.n = tid.val := by
          rw [Nat.mul_comm tid.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt hm2, Nat.add_zero]
        rw [← h1, heq', h2]
      have hr : mask2.toNat = maskOut.toNat := by
        rw [hq] at heq'; omega
      exact ⟨(Fin.ext hq).symm, (BitVec.eq_of_toNat_eq hr).symm⟩
    · have hne : idx ≠ memoSlotIdx tid2 mask2 := fun h => heq h.symm
      rw [show memo' = memo.setIfInBounds idx (some ⟨tid, c'⟩) from rfl,
        Array.getElem?_setIfInBounds, ite_eq_right hne] at hget2
      exact hwf.2 tid2 mask2 tid' c2 hget2
  | none =>
    let c' := cacheModuleSummary (solveOpenModule lib[tid.val] maskOut)
    refine ⟨(c', memo, 1), rfl, fun hwf => ?_⟩
    exfalso
    have hlt : idx < memo.size := by rw [hwf.1]; exact memoSlotIdx_lt tid maskOut
    rw [Array.getElem?_eq_getElem hlt] at hget; cases hget

/-- One stage record produced by the backward memoized sweep: holds the stage's cached
summary (including `O(1)` `flatRanks`) and its cumulative Even rank shift `shift = R_tail`. -/
structure StagePlan {I : PortSig} (M : OpenParitySys I I) where
  cached : CachedTemplateSummary M
  shift : Nat

/-- Result of the compositional backward-interface chain solver on `chainHcomp lib B stages`:
holds the two-sided certified `ModuleSummary (chainHcomp lib B stages)` built via
`cert_hcomp_linear` + `oddCert_hcomp_linear`, the linear-sweep stage plans, the cached
terminal summary, the updated memo table, and the exact count of template solver calls. -/
structure ChainSolveResult {I O : PortSig} (lib : Array (OpenParitySys I I))
    (B : OpenParitySys I O) (stages : List (Fin lib.size)) where
  summary : ModuleSummary (chainHcomp lib B stages)
  stageShifts : List ((tid : Fin lib.size) × StagePlan lib[tid.val])
  termCached : CachedTemplateSummary B
  memo : SummaryMemo lib
  templateSolves : Nat

/-- Backward memoized solver over `stages`: solves `B` once, then walks right-to-left looking up
`(tid, maskNext)` in `memo` and pasting BOTH Even (`cert_hcomp_linear`) and Odd
(`oddCert_hcomp_linear`) certificates across every interface. -/
def solveModularChainAux {I O : PortSig} (lib : Array (OpenParitySys I I))
    (hff : ∀ tid : Fin lib.size, FeedForward lib[tid.val])
    (B : OpenParitySys I O) (maskTerm : BitVec O.n)
    (memo : SummaryMemo lib) :
    (stages : List (Fin lib.size)) → ChainSolveResult lib B stages
  | [] =>
    let cB := cacheModuleSummary (solveOpenModule B maskTerm)
    ⟨cB.summary, [], cB, memo, 0⟩
  | tid :: rest =>
    let tailRes := solveModularChainAux lib hff B maskTerm memo rest
    let got := getOrSolveTemplate lib tailRes.memo tid tailRes.summary.maskIn
    let cStage := got.val.1
    let sumStage := cStage.summary
    let memo' := got.val.2.1
    let usedSolve := got.val.2.2
    have hMaskEq : sumStage.maskOut = tailRes.summary.maskIn := got.property.1
    have hCompat : InterfaceCompat sumStage.W tailRes.summary.W := by
      intro j hj
      rw [sumStage.out_agree j, hMaskEq] at hj
      rw [tailRes.summary.in_agree j]
      exact hj
    have hCompatOdd : ∀ j : Fin I.n, sumStage.W (.out j) = false → tailRes.summary.W (.inp j) = false := by
      intro j hj
      rw [sumStage.out_agree j, hMaskEq] at hj
      rw [tailRes.summary.in_agree j]
      exact hj
    let Rtail := tailRes.summary.rankBound
    let RtailOdd := tailRes.summary.oddRankBound
    let pastedCert : OpenParityCert (hcomp lib[tid.val] (chainHcomp lib B rest))
        (pastedRegion sumStage.W tailRes.summary.W)
        (pastedStrategy sumStage.σ tailRes.summary.σ)
        (pastedRank sumStage.rank tailRes.summary.rank Rtail) :=
      cert_hcomp_linear lib[tid.val] (chainHcomp lib B rest) Rtail
        (hff tid) hCompat tailRes.summary.bounded sumStage.cert tailRes.summary.cert
    let pastedOddCert : OddOpenParityCert (hcomp lib[tid.val] (chainHcomp lib B rest))
        (pastedRegion sumStage.W tailRes.summary.W)
        (pastedStrategy sumStage.σOdd tailRes.summary.σOdd)
        (pastedRank sumStage.rankOdd tailRes.summary.rankOdd RtailOdd) :=
      oddCert_hcomp_linear lib[tid.val] (chainHcomp lib B rest) RtailOdd
        (hff tid) hCompatOdd tailRes.summary.oddBounded sumStage.oddCert tailRes.summary.oddCert
    let combinedSummary : ModuleSummary (hcomp lib[tid.val] (chainHcomp lib B rest)) :=
      { maskOut := tailRes.summary.maskOut
        maskIn := sumStage.maskIn
        W := pastedRegion sumStage.W tailRes.summary.W
        σ := pastedStrategy sumStage.σ tailRes.summary.σ
        rank := pastedRank sumStage.rank tailRes.summary.rank Rtail
        rankBound := sumStage.rankBound + Rtail
        σOdd := pastedStrategy sumStage.σOdd tailRes.summary.σOdd
        rankOdd := pastedRank sumStage.rankOdd tailRes.summary.rankOdd RtailOdd
        oddRankBound := sumStage.oddRankBound + RtailOdd
        cert := pastedCert
        oddCert := pastedOddCert
        out_agree := fun o => tailRes.summary.out_agree o
        in_agree := fun i => sumStage.in_agree i
        bounded := fun u hu => by
          cases u with
          | inp i =>
            have := sumStage.bounded (.inp i) hu
            simp only [pastedRank]; omega
          | mid x =>
            simp only [pastedRegion, pastedRank] at hu ⊢
            split at hu <;> rename_i h1
            · simp only [h1, ↓reduceDIte]
              have := sumStage.bounded (.mid ⟨x.val, h1⟩) hu; omega
            · split at hu <;> rename_i h2
              · simp only [h1, h2, ↓reduceDIte]
                have := tailRes.summary.bounded (.inp ⟨x.val - lib[tid.val].k, by omega⟩) hu; omega
              · simp only [h1, h2, ↓reduceDIte]
                have := tailRes.summary.bounded (.mid ⟨x.val - (lib[tid.val].k + I.n), by omega⟩) hu; omega
          | out o =>
            have := tailRes.summary.bounded (.out o) hu
            simp only [pastedRank]; omega
        oddBounded := fun u hu => by
          cases u with
          | inp i =>
            have := sumStage.oddBounded (.inp i) hu
            simp only [pastedRank]; omega
          | mid x =>
            simp only [pastedRegion, pastedRank] at hu ⊢
            split at hu <;> rename_i h1
            · simp only [h1, ↓reduceDIte]
              have := sumStage.oddBounded (.mid ⟨x.val, h1⟩) hu; omega
            · split at hu <;> rename_i h2
              · simp only [h1, h2, ↓reduceDIte]
                have := tailRes.summary.oddBounded (.inp ⟨x.val - lib[tid.val].k, by omega⟩) hu; omega
              · simp only [h1, h2, ↓reduceDIte]
                have := tailRes.summary.oddBounded (.mid ⟨x.val - (lib[tid.val].k + I.n), by omega⟩) hu; omega
          | out o =>
            have := tailRes.summary.oddBounded (.out o) hu
            simp only [pastedRank]; omega }
    ⟨combinedSummary, ⟨tid, ⟨cStage, Rtail⟩⟩ :: tailRes.stageShifts, tailRes.termCached,
     memo', tailRes.templateSolves + usedSolve⟩

/-- Entry point for compositional memoized chain solving (`solveModularChainCertifying`). -/
def solveModularChainCertifying {I O : PortSig} (lib : Array (OpenParitySys I I))
    (hff : ∀ tid : Fin lib.size, FeedForward lib[tid.val])
    (B : OpenParitySys I O) (maskTerm : BitVec O.n)
    (stages : List (Fin lib.size)) : ChainSolveResult lib B stages :=
  solveModularChainAux lib hff B maskTerm (emptyMemo lib) stages

/-- **Two-Sided Compositional Chain Certificate Soundness Theorem (`modularChain_cert_valid`)**:
`solveModularChainCertifying` yields a kernel-verified **two-sided exact** `BothSidedOpenCert`
(`OpenParityCert` on `W = true` AND `OddOpenParityCert` on `W = false`) for the composed
`k`-stage system `chainHcomp lib B stages`, matching `maskTerm` on all outputs. -/
theorem modularChain_cert_valid {I O : PortSig} (lib : Array (OpenParitySys I I))
    (hff : ∀ tid : Fin lib.size, FeedForward lib[tid.val])
    (B : OpenParitySys I O) (maskTerm : BitVec O.n) (stages : List (Fin lib.size)) :
    let res := solveModularChainCertifying lib hff B maskTerm stages
    BothSidedOpenCert (chainHcomp lib B stages)
      res.summary.W res.summary.σ res.summary.rank res.summary.σOdd res.summary.rankOdd ∧
    (∀ o : Fin O.n, res.summary.W (.out o) = maskTerm.getLsbD o.val) := by
  intro res
  refine ⟨⟨res.summary.cert, res.summary.oddCert⟩, ?_⟩
  have hmask : ∀ (m : SummaryMemo lib) (st : List (Fin lib.size)),
      (solveModularChainAux lib hff B maskTerm m st).summary.maskOut = maskTerm := by
    intro m st
    induction st with
    | nil => rfl
    | cons _ _ ih => exact ih
  intro o
  rw [res.summary.out_agree o]
  exact congrArg (·.getLsbD o.val) (hmask (emptyMemo lib) stages)

/-- **Memoized Template Solve-Count Theorem (`modularChain_memo_bound`)**:
Regardless of chain length `k = stages.length`, the total number of template solver calls is
bounded by `lib.size * 2 ^ I.n` (for a single template with `b = I.n` interface ports, at
most `2 ^ b` solves even for `k = 1,000` stages!). -/
theorem modularChain_memo_bound {I O : PortSig} (lib : Array (OpenParitySys I I))
    (hff : ∀ tid : Fin lib.size, FeedForward lib[tid.val])
    (B : OpenParitySys I O) (maskTerm : BitVec O.n) (stages : List (Fin lib.size)) :
    (solveModularChainCertifying lib hff B maskTerm stages).templateSolves ≤
      lib.size * 2 ^ I.n := by
  have haux : ∀ (memo : SummaryMemo lib) (st : List (Fin lib.size)),
      MemoWF lib memo →
      let r := solveModularChainAux lib hff B maskTerm memo st
      MemoWF lib r.memo ∧ filledSlots r.memo = filledSlots memo + r.templateSolves := by
    intro memo st
    induction st with
    | nil =>
      intro hwf
      exact ⟨hwf, by simp [solveModularChainAux]⟩
    | cons tid rest ih =>
      intro hwf
      obtain ⟨hwf1, hfill1⟩ := ih hwf
      let tailRes := solveModularChainAux lib hff B maskTerm memo rest
      let got := getOrSolveTemplate lib tailRes.memo tid tailRes.summary.maskIn
      obtain ⟨hwf2, hfill2, _⟩ := got.property.2 hwf1
      change MemoWF lib got.val.2.1 ∧
        filledSlots got.val.2.1 = filledSlots memo + (tailRes.templateSolves + got.val.2.2)
      exact ⟨hwf2, (hfill2.trans (congrArg (· + got.val.2.2) hfill1)).trans (Nat.add_assoc _ _ _)⟩
  obtain ⟨hwfEnd, hfillEnd⟩ := haux (emptyMemo lib) stages (emptyMemo_wf lib)
  have hle := filledSlots_le_size (solveModularChainAux lib hff B maskTerm (emptyMemo lib) stages).memo
  rw [hwfEnd.1] at hle
  rw [filledSlots_empty] at hfillEnd
  unfold solveModularChainCertifying
  omega

/-- Single-template specialization: `k` chained copies of `M : I ↛ I` solve `M` at most `2 ^ I.n` times! -/
theorem cloneChain_memo_bound {I O : PortSig} (M : OpenParitySys I I) (hff : FeedForward M)
    (B : OpenParitySys I O) (maskTerm : BitVec O.n) (k : Nat) :
    (solveModularChainCertifying #[M] (fun tid => by
        have hlt : tid.val < 1 := tid.isLt
        have hz : tid.val = 0 := by omega
        simpa [hz] using hff) B maskTerm (List.replicate k ⟨0, Nat.zero_lt_one⟩)).templateSolves ≤
      2 ^ I.n := by
  have h := modularChain_memo_bound #[M] (fun tid => by
    have hlt : tid.val < 1 := tid.isLt
    have hz : tid.val = 0 := by omega
    simpa [hz] using hff) B maskTerm (List.replicate k ⟨0, Nat.zero_lt_one⟩)
  simpa using h

/-! ### 2.3 Single-Pass Tail-Recursive `O(n)` Rank-Shift Materialization Sweep -/

private theorem cached_flatRank_inp {I O : PortSig} {M : OpenParitySys I O}
    (c : CachedTemplateSummary M) (j : Fin I.n) :
    val c.flatRanks j.val = c.summary.rank (.inp j) := by
  let idx : Fin (sysNodeCount M) := ⟨j.val, by unfold sysNodeCount; omega⟩
  have h := c.flatRanks_eq idx
  have hfn : flatNode idx = Node.inp j := by
    unfold flatNode; simp only [idx, j.isLt, ↓reduceDIte]
  rw [hfn] at h
  simp only [val, idx] at h ⊢
  rw [h]; rfl

private theorem cached_flatRank_mid {I O : PortSig} {M : OpenParitySys I O}
    (c : CachedTemplateSummary M) (x : Fin M.k) :
    val c.flatRanks (I.n + x.val) = c.summary.rank (.mid x) := by
  let idx : Fin (sysNodeCount M) := ⟨I.n + x.val, by unfold sysNodeCount; omega⟩
  have h := c.flatRanks_eq idx
  have h1 : ¬ (I.n + x.val < I.n) := by omega
  have h2 : I.n + x.val < I.n + M.k := by omega
  have hfn : flatNode idx = Node.mid x := by
    unfold flatNode; simp only [idx, h1, h2, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp only; omega)
  rw [hfn] at h
  simp only [val, idx] at h ⊢
  rw [h]; rfl

private theorem cached_flatRank_out {I O : PortSig} {M : OpenParitySys I O}
    (c : CachedTemplateSummary M) (o : Fin O.n) :
    val c.flatRanks (I.n + M.k + o.val) = c.summary.rank (.out o) := by
  let idx : Fin (sysNodeCount M) := ⟨I.n + M.k + o.val, by unfold sysNodeCount; omega⟩
  have h := c.flatRanks_eq idx
  have h1 : ¬ (I.n + M.k + o.val < I.n) := by omega
  have h2 : ¬ (I.n + M.k + o.val < I.n + M.k) := by omega
  have hfn : flatNode idx = Node.out o := by
    unfold flatNode; simp only [idx, h1, h2, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp only; omega)
  rw [hfn] at h
  simp only [val, idx] at h ⊢
  rw [h]; rfl

/-- Tail-recursive loop appending `rem` shifted entries `f idx + shift, ..., f (idx + rem - 1) + shift`
in `O(rem)` operations and `O(1)` call-stack space. -/
private def pushShiftedTail (f : Nat → Nat) (shift : Nat) :
    Nat → Nat → Array Nat × Nat → Array Nat × Nat
  | _, 0, acc => acc
  | idx, rem + 1, acc =>
    pushShiftedTail f shift (idx + 1) rem (acc.1.push (f idx + shift), acc.2 + 1)

private def pushShiftedLoop (f : Nat → Nat) (shift n : Nat) (acc : Array Nat × Nat) :
    Array Nat × Nat :=
  pushShiftedTail f shift 0 n acc

private theorem pushShiftedTail_spec (f : Nat → Nat) (shift : Nat) :
    ∀ (rem idx : Nat) (acc : Array Nat × Nat),
      let res := pushShiftedTail f shift idx rem acc
      res.1.size = acc.1.size + rem ∧
      res.2 = acc.2 + rem ∧
      (∀ j, j < acc.1.size → res.1[j]? = acc.1[j]?) ∧
      (∀ i, i < rem → res.1[acc.1.size + i]? = some (f (idx + i) + shift))
  | 0, idx, acc => by
    dsimp only [pushShiftedTail]
    rw [Nat.add_zero, Nat.add_zero]
    exact ⟨rfl, rfl, fun _ _ => rfl, fun _ h => by omega⟩
  | rem + 1, idx, acc => by
    have hrec := pushShiftedTail_spec f shift rem (idx + 1) (acc.1.push (f idx + shift), acc.2 + 1)
    have hsz' : (acc.1.push (f idx + shift)).size = acc.1.size + 1 := Array.size_push ..
    dsimp only [pushShiftedTail]
    dsimp only at hrec
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro j hj
      have h1 := hrec.2.2.1 j (by omega)
      rw [h1]
      rw [Array.getElem?_push, ite_eq_right (by omega)]
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        have h1 := hrec.2.2.1 acc.1.size (by omega)
        rw [h1]
        exact Array.getElem?_push_size
      | succ i' =>
        have h1 := hrec.2.2.2 i' (by omega)
        have hidx : acc.1.size + (i' + 1) = (acc.1.push (f idx + shift)).size + i' := by omega
        have harg : idx + (i' + 1) = idx + 1 + i' := by omega
        rw [hidx, harg]
        exact h1

private theorem pushShiftedLoop_spec (f : Nat → Nat) (shift n : Nat) (acc : Array Nat × Nat) :
    let res := pushShiftedLoop f shift n acc
    res.1.size = acc.1.size + n ∧
    res.2 = acc.2 + n ∧
    (∀ j, j < acc.1.size → res.1[j]? = acc.1[j]?) ∧
    (∀ i, i < n → res.1[acc.1.size + i]? = some (f i + shift)) := by
  have h := pushShiftedTail_spec f shift n 0 acc
  simpa [pushShiftedLoop] using h

/-- Materialize the internal/interface ranks of all stages in ONE linear tail-recursive sweep
using pre-tabulated `O(1)` `flatRanks` array reads (`cached.flatRanks`). -/
private def materializeChainBody {I O : PortSig} (lib : Array (OpenParitySys I I))
    (B : OpenParitySys I O) (termCached : CachedTemplateSummary B) :
    List ((tid : Fin lib.size) × StagePlan lib[tid.val]) → Array Nat × Nat → Array Nat × Nat
  | [], acc =>
    let acc1 := pushShiftedLoop (fun j => val termCached.flatRanks (I.n + j)) 0 B.k acc
    pushShiftedLoop (fun j => val termCached.flatRanks (I.n + B.k + j)) 0 O.n acc1
  | ⟨tid, plan⟩ :: rest, acc =>
    let acc1 := pushShiftedLoop
      (fun j => val plan.cached.flatRanks (I.n + j)) plan.shift lib[tid.val].k acc
    let acc2 := match rest with
      | [] => pushShiftedLoop (fun j => val termCached.flatRanks j) 0 I.n acc1
      | ⟨_, plan2⟩ :: _ =>
        pushShiftedLoop (fun j => val plan2.cached.flatRanks j) plan2.shift I.n acc1
    materializeChainBody lib B termCached rest acc2

/-- Single-pass tail-recursive `O(n)` rank-shift materializer for a solved modular chain:
reads pre-tabulated `flatRanks` in `O(1)` per node and emits the exact global rank array
for `chainHcomp lib B stages` in `EXACTLY chainNodeCount lib B stages` rank additions. -/
def materializeChainRanksCounted {I O : PortSig} (lib : Array (OpenParitySys I I))
    (B : OpenParitySys I O) {stages : List (Fin lib.size)}
    (res : ChainSolveResult lib B stages) : Array Nat × Nat :=
  let initCap := Array.emptyWithCapacity (chainNodeCount lib B stages)
  let acc0 := match res.stageShifts with
    | [] => pushShiftedLoop (fun j => val res.termCached.flatRanks j) 0 I.n (initCap, 0)
    | ⟨_, plan0⟩ :: _ =>
      pushShiftedLoop (fun j => val plan0.cached.flatRanks j) plan0.shift I.n (initCap, 0)
  materializeChainBody lib B res.termCached res.stageShifts acc0

private theorem stageShifts_map_fst {I O : PortSig} (lib : Array (OpenParitySys I I))
    (hff : ∀ tid : Fin lib.size, FeedForward lib[tid.val])
    (B : OpenParitySys I O) (maskTerm : BitVec O.n) (memo : SummaryMemo lib)
    (stages : List (Fin lib.size)) :
    (solveModularChainAux lib hff B maskTerm memo stages).stageShifts.map Sigma.fst = stages := by
  induction stages with
  | nil => rfl
  | cons tid rest ih =>
    simp [solveModularChainAux, ih]

private theorem materializeChainBody_size_ops {I O : PortSig} (lib : Array (OpenParitySys I I))
    (B : OpenParitySys I O) (termCached : CachedTemplateSummary B)
    (plans : List ((tid : Fin lib.size) × StagePlan lib[tid.val]))
    (acc : Array Nat × Nat) :
    let out := materializeChainBody lib B termCached plans acc
    let bodyNodes := (plans.map fun p => lib[p.1.val].k + I.n).sum + B.k + O.n
    out.1.size = acc.1.size + bodyNodes ∧ out.2 = acc.2 + bodyNodes := by
  induction plans generalizing acc with
  | nil =>
    simp only [materializeChainBody, List.map_nil, List.sum_nil, Nat.zero_add]
    have h1 := pushShiftedLoop_spec (fun j => val termCached.flatRanks (I.n + j)) 0 B.k acc
    have h2 := pushShiftedLoop_spec (fun j => val termCached.flatRanks (I.n + B.k + j)) 0 O.n
      (pushShiftedLoop (fun j => val termCached.flatRanks (I.n + j)) 0 B.k acc)
    exact ⟨by omega, by omega⟩
  | cons p rest ih =>
    rcases p with ⟨tid, plan⟩
    simp only [materializeChainBody, List.map_cons, List.sum_cons]
    have h1 := pushShiftedLoop_spec
      (fun j => val plan.cached.flatRanks (I.n + j)) plan.shift lib[tid.val].k acc
    cases rest with
    | nil =>
      let acc1 := pushShiftedLoop (fun j => val plan.cached.flatRanks (I.n + j)) plan.shift lib[tid.val].k acc
      let acc2 := pushShiftedLoop (fun j => val termCached.flatRanks j) 0 I.n acc1
      have h1' : acc1.1.size = acc.1.size + lib[tid.val].k ∧ acc1.2 = acc.2 + lib[tid.val].k := ⟨h1.1, h1.2.1⟩
      have h2 := pushShiftedLoop_spec (fun j => val termCached.flatRanks j) 0 I.n acc1
      have h2' : acc2.1.size = acc1.1.size + I.n ∧ acc2.2 = acc1.2 + I.n := ⟨h2.1, h2.2.1⟩
      have hrec := ih acc2
      simp only [List.map_nil, List.sum_nil, Nat.zero_add] at hrec ⊢
      change (materializeChainBody lib B termCached [] acc2).1.size = _ ∧
        (materializeChainBody lib B termCached [] acc2).2 = _
      exact ⟨by omega, by omega⟩
    | cons p2 rest2 =>
      rcases p2 with ⟨tid2, plan2⟩
      let acc1 := pushShiftedLoop (fun j => val plan.cached.flatRanks (I.n + j)) plan.shift lib[tid.val].k acc
      let acc2 := pushShiftedLoop (fun j => val plan2.cached.flatRanks j) plan2.shift I.n acc1
      have h1' : acc1.1.size = acc.1.size + lib[tid.val].k ∧ acc1.2 = acc.2 + lib[tid.val].k := ⟨h1.1, h1.2.1⟩
      have h2 := pushShiftedLoop_spec (fun j => val plan2.cached.flatRanks j) plan2.shift I.n acc1
      have h2' : acc2.1.size = acc1.1.size + I.n ∧ acc2.2 = acc1.2 + I.n := ⟨h2.1, h2.2.1⟩
      have hrec := ih acc2
      simp only [List.map_cons, List.sum_cons] at hrec ⊢
      change (materializeChainBody lib B termCached (⟨tid2, plan2⟩ :: rest2) acc2).1.size = _ ∧
        (materializeChainBody lib B termCached (⟨tid2, plan2⟩ :: rest2) acc2).2 = _
      exact ⟨by omega, by omega⟩

private theorem sum_stage_nodes_eq {I O : PortSig} (lib : Array (OpenParitySys I I))
    (B : OpenParitySys I O) (plans : List ((tid : Fin lib.size) × StagePlan lib[tid.val])) :
    I.n + ((plans.map fun p => lib[p.1.val].k + I.n).sum + B.k + O.n) =
    chainNodeCount lib B (plans.map Sigma.fst) := by
  induction plans with
  | nil => simp [chainNodeCount]; omega
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, chainNodeCount] at ih ⊢
    omega

/-- **Exact Linear-in-`k` Pasting Cost Theorem (`modularChain_pasting_linear`)**:
Materializing all global ranks of `chainHcomp lib B stages` takes **strictly `chainNodeCount lib B stages`**
`O(1)` flat-array rank additions (linear in `k`, tail-recursive), and produces an array of exact
size `sysNodeCount (chainHcomp lib B stages)`. -/
theorem modularChain_pasting_linear {I O : PortSig} (lib : Array (OpenParitySys I I))
    (hff : ∀ tid : Fin lib.size, FeedForward lib[tid.val])
    (B : OpenParitySys I O) (maskTerm : BitVec O.n) (stages : List (Fin lib.size)) :
    let res := solveModularChainCertifying lib hff B maskTerm stages
    let mat := materializeChainRanksCounted lib B res
    mat.1.size = sysNodeCount (chainHcomp lib B stages) ∧
    mat.2 = chainNodeCount lib B stages := by
  intro res mat
  have hmap : res.stageShifts.map Sigma.fst = stages :=
    stageShifts_map_fst lib hff B maskTerm (emptyMemo lib) stages
  have hsum := sum_stage_nodes_eq lib B res.stageShifts
  rw [hmap] at hsum
  unfold mat materializeChainRanksCounted
  dsimp only
  have hemp : (Array.emptyWithCapacity (α := Nat) (chainNodeCount lib B stages)).size = 0 := rfl
  cases hpl : res.stageShifts with
  | nil =>
    let acc0 := pushShiftedLoop (fun j => val res.termCached.flatRanks j) 0 I.n
      (Array.emptyWithCapacity (chainNodeCount lib B stages), 0)
    have h0 := pushShiftedLoop_spec (fun j => val res.termCached.flatRanks j) 0 I.n
      (Array.emptyWithCapacity (chainNodeCount lib B stages), 0)
    have h0' : acc0.1.size = I.n ∧ acc0.2 = I.n := ⟨by rw [h0.1, hemp, Nat.zero_add], by rw [h0.2.1, Nat.zero_add]⟩
    have h1 := materializeChainBody_size_ops lib B res.termCached [] acc0
    rw [hpl] at hsum
    rw [← chainNodeCount_eq_sysNodeCount]
    change (materializeChainBody lib B res.termCached [] acc0).1.size = _ ∧
      (materializeChainBody lib B res.termCached [] acc0).2 = _
    exact ⟨by omega, by omega⟩
  | cons p0 rest0 =>
    rcases p0 with ⟨tid0, plan0⟩
    let acc0 := pushShiftedLoop (fun j => val plan0.cached.flatRanks j) plan0.shift I.n
      (Array.emptyWithCapacity (chainNodeCount lib B stages), 0)
    have h0 := pushShiftedLoop_spec (fun j => val plan0.cached.flatRanks j) plan0.shift I.n
      (Array.emptyWithCapacity (chainNodeCount lib B stages), 0)
    have h0' : acc0.1.size = I.n ∧ acc0.2 = I.n := ⟨by rw [h0.1, hemp, Nat.zero_add], by rw [h0.2.1, Nat.zero_add]⟩
    have h1 := materializeChainBody_size_ops lib B res.termCached (⟨tid0, plan0⟩ :: rest0) acc0
    rw [hpl] at hsum
    rw [← chainNodeCount_eq_sysNodeCount]
    change (materializeChainBody lib B res.termCached (⟨tid0, plan0⟩ :: rest0) acc0).1.size = _ ∧
      (materializeChainBody lib B res.termCached (⟨tid0, plan0⟩ :: rest0) acc0).2 = _
    exact ⟨by omega, by omega⟩

private theorem headInpRank_eq {I O : PortSig} (lib : Array (OpenParitySys I I))
    (hff : ∀ tid : Fin lib.size, FeedForward lib[tid.val])
    (B : OpenParitySys I O) (maskTerm : BitVec O.n) (memo : SummaryMemo lib)
    (stages : List (Fin lib.size)) (j : Fin I.n) :
    let res := solveModularChainAux lib hff B maskTerm memo stages
    (match res.stageShifts with
     | [] => res.termCached.summary.rank (.inp j)
     | ⟨_, p0⟩ :: _ => p0.cached.summary.rank (.inp j) + p0.shift) =
    res.summary.rank (.inp j) := by
  cases stages with
  | nil => rfl
  | cons tid rest => rfl

private theorem materializeChainBody_eq_certRank {I O : PortSig} (lib : Array (OpenParitySys I I))
    (hff : ∀ tid : Fin lib.size, FeedForward lib[tid.val])
    (B : OpenParitySys I O) (maskTerm : BitVec O.n) (memo : SummaryMemo lib)
    (stages : List (Fin lib.size)) (acc : Array Nat × Nat) :
    let res := solveModularChainAux lib hff B maskTerm memo stages
    let out := materializeChainBody lib B res.termCached res.stageShifts acc
    (∀ q, q < acc.1.size → out.1[q]? = acc.1[q]?) ∧
    (∀ x : Fin (chainHcomp lib B stages).k,
      out.1[acc.1.size + x.val]? = some (res.summary.rank (.mid x))) ∧
    (∀ o : Fin O.n,
      out.1[acc.1.size + (chainHcomp lib B stages).k + o.val]? = some (res.summary.rank (.out o))) := by
  induction stages generalizing acc with
  | nil =>
    let cB := cacheModuleSummary (solveOpenModule B maskTerm)
    let acc1 := pushShiftedLoop (fun j => val cB.flatRanks (I.n + j)) 0 B.k acc
    have h1 := pushShiftedLoop_spec (fun j => val cB.flatRanks (I.n + j)) 0 B.k acc
    have h2 := pushShiftedLoop_spec (fun j => val cB.flatRanks (I.n + B.k + j)) 0 O.n acc1
    have h1sz : acc1.1.size = acc.1.size + B.k := h1.1
    change (∀ q, q < acc.1.size → (pushShiftedLoop (fun j => val cB.flatRanks (I.n + B.k + j)) 0 O.n acc1).1[q]? = acc.1[q]?) ∧
      (∀ x : Fin B.k, (pushShiftedLoop (fun j => val cB.flatRanks (I.n + B.k + j)) 0 O.n acc1).1[acc.1.size + x.val]? = some (cB.summary.rank (.mid x))) ∧
      (∀ o : Fin O.n, (pushShiftedLoop (fun j => val cB.flatRanks (I.n + B.k + j)) 0 O.n acc1).1[acc.1.size + B.k + o.val]? = some (cB.summary.rank (.out o)))
    refine ⟨fun q hq => (h2.2.2.1 q (by omega)).trans (h1.2.2.1 q hq), ?_, ?_⟩
    · intro x
      rw [h2.2.2.1 (acc.1.size + x.val) (by omega), h1.2.2.2 x.val x.isLt, Nat.add_zero, cached_flatRank_mid]
    · intro o
      rw [show acc.1.size + B.k + o.val = acc1.1.size + o.val by omega, h2.2.2.2 o.val o.isLt,
        Nat.add_zero, cached_flatRank_out]
  | cons tid rest ih =>
    let tailRes := solveModularChainAux lib hff B maskTerm memo rest
    let got := getOrSolveTemplate lib tailRes.memo tid tailRes.summary.maskIn
    let cStage := got.val.1
    let sumStage := cStage.summary
    let Rtail := tailRes.summary.rankBound
    let acc1 := pushShiftedLoop (fun j => val cStage.flatRanks (I.n + j)) Rtail lib[tid.val].k acc
    have h1 := pushShiftedLoop_spec (fun j => val cStage.flatRanks (I.n + j)) Rtail lib[tid.val].k acc
    have h1sz : acc1.1.size = acc.1.size + lib[tid.val].k := h1.1
    let acc2 := match tailRes.stageShifts with
      | [] => pushShiftedLoop (fun j => val tailRes.termCached.flatRanks j) 0 I.n acc1
      | ⟨_, plan2⟩ :: _ =>
        pushShiftedLoop (fun j => val plan2.cached.flatRanks j) plan2.shift I.n acc1
    have h2 : acc2.1.size = acc1.1.size + I.n ∧
        (∀ q, q < acc1.1.size → acc2.1[q]? = acc1.1[q]?) ∧
        (∀ j : Fin I.n, acc2.1[acc1.1.size + j.val]? = some (tailRes.summary.rank (.inp j))) := by
      have hinp := headInpRank_eq lib hff B maskTerm memo rest
      cases hsh : tailRes.stageShifts with
      | nil =>
        have hp := pushShiftedLoop_spec (fun j => val tailRes.termCached.flatRanks j) 0 I.n acc1
        refine ⟨by simp only [acc2, hsh]; exact hp.1,
          fun q hq => by simp only [acc2, hsh]; exact hp.2.2.1 q hq, ?_⟩
        intro j
        have h1j := hinp j
        simp only [tailRes, hsh] at h1j
        have h2j := hp.2.2.2 j.val j.isLt
        rw [Nat.add_zero, cached_flatRank_inp tailRes.termCached j] at h2j
        simp only [acc2, hsh]
        rw [h2j, h1j]
      | cons p2 rest2 =>
        rcases p2 with ⟨tid2, plan2⟩
        have hp := pushShiftedLoop_spec (fun j => val plan2.cached.flatRanks j) plan2.shift I.n acc1
        refine ⟨by simp only [acc2, hsh]; exact hp.1,
          fun q hq => by simp only [acc2, hsh]; exact hp.2.2.1 q hq, ?_⟩
        intro j
        have h1j := hinp j
        simp only [tailRes, hsh] at h1j
        have h2j := hp.2.2.2 j.val j.isLt
        rw [cached_flatRank_inp plan2.cached j] at h2j
        simp only [acc2, hsh]
        rw [h2j, h1j]
    have hrec := ih acc2
    change (∀ q, q < acc.1.size → (materializeChainBody lib B tailRes.termCached tailRes.stageShifts acc2).1[q]? = acc.1[q]?) ∧
      (∀ x : Fin (lib[tid.val].k + I.n + (chainHcomp lib B rest).k),
        (materializeChainBody lib B tailRes.termCached tailRes.stageShifts acc2).1[acc.1.size + x.val]? =
        some (pastedRank sumStage.rank tailRes.summary.rank Rtail (.mid x))) ∧
      (∀ o : Fin O.n,
        (materializeChainBody lib B tailRes.termCached tailRes.stageShifts acc2).1[acc.1.size + (lib[tid.val].k + I.n + (chainHcomp lib B rest).k) + o.val]? =
        some (pastedRank sumStage.rank tailRes.summary.rank Rtail (.out o)))
    refine ⟨fun q hq => (hrec.1 q (by omega)).trans ((h2.2.1 q (by omega)).trans (h1.2.2.1 q hq)), ?_, ?_⟩
    · intro x
      simp only [pastedRank]
      by_cases hx1 : x.val < lib[tid.val].k
      · simp only [hx1, ↓reduceDIte]
        rw [hrec.1 _ (by omega), h2.2.1 _ (by omega), h1.2.2.2 x.val hx1,
          cached_flatRank_mid cStage ⟨x.val, hx1⟩]
      · by_cases hx2 : x.val < lib[tid.val].k + I.n
        · simp only [hx1, hx2, ↓reduceDIte]
          let j : Fin I.n := ⟨x.val - lib[tid.val].k, by omega⟩
          have heq : acc.1.size + x.val = acc1.1.size + j.val := by simp [j]; omega
          rw [heq, hrec.1 _ (by omega), h2.2.2 j]
        · simp only [hx1, hx2, ↓reduceDIte]
          let y : Fin (chainHcomp lib B rest).k := ⟨x.val - (lib[tid.val].k + I.n), by omega⟩
          have heq : acc.1.size + x.val = acc2.1.size + y.val := by simp [y]; omega
          rw [heq, hrec.2.1 y]
    · intro o
      simp only [pastedRank]
      have heq : acc.1.size + (lib[tid.val].k + I.n + (chainHcomp lib B rest).k) + o.val =
          acc2.1.size + (chainHcomp lib B rest).k + o.val := by omega
      rw [heq, hrec.2.2 o]

/-- **Exact Agreement Between Single-Pass `O(n)` Rank Array & `cert_hcomp_linear` Rank
(`materializeChainRanks_eq_certRank`)**:
Every entry `idx` of `materializeChainRanksCounted` equals the exact `OpenParityCert` rank
of `flatNode idx` in `chainHcomp lib B stages`! -/
theorem materializeChainRanks_eq_certRank {I O : PortSig} (lib : Array (OpenParitySys I I))
    (hff : ∀ tid : Fin lib.size, FeedForward lib[tid.val])
    (B : OpenParitySys I O) (maskTerm : BitVec O.n) (stages : List (Fin lib.size))
    (idx : Fin (sysNodeCount (chainHcomp lib B stages))) :
    let res := solveModularChainCertifying lib hff B maskTerm stages
    (materializeChainRanksCounted lib B res).1[idx.val]? =
      some (res.summary.rank (flatNode idx)) := by
  intro res
  have hinp := headInpRank_eq lib hff B maskTerm (emptyMemo lib) stages
  let initCap := Array.emptyWithCapacity (α := Nat) (chainNodeCount lib B stages)
  have hemp : initCap.size = 0 := rfl
  let acc0 := match res.stageShifts with
    | [] => pushShiftedLoop (fun j => val res.termCached.flatRanks j) 0 I.n (initCap, 0)
    | ⟨_, plan0⟩ :: _ =>
      pushShiftedLoop (fun j => val plan0.cached.flatRanks j) plan0.shift I.n (initCap, 0)
  have hacc0 : acc0.1.size = I.n ∧
      ∀ j : Fin I.n, acc0.1[j.val]? = some (res.summary.rank (.inp j)) := by
    cases hsh : res.stageShifts with
    | nil =>
      have hp := pushShiftedLoop_spec (fun j => val res.termCached.flatRanks j) 0 I.n (initCap, 0)
      refine ⟨by simp only [acc0, hsh]; rw [hp.1, hemp, Nat.zero_add], fun j => ?_⟩
      have h1 : (match res.stageShifts with
          | [] => res.termCached.summary.rank (.inp j)
          | ⟨_, p0⟩ :: _ => p0.cached.summary.rank (.inp j) + p0.shift) = res.summary.rank (.inp j) := hinp j
      rw [hsh] at h1
      dsimp only at h1
      have h2 := hp.2.2.2 j.val j.isLt
      simp only [hemp, Nat.zero_add] at h2
      rw [cached_flatRank_inp res.termCached j] at h2
      simp only [acc0, hsh]
      rw [h2]
      exact congrArg some h1
    | cons p0 rest0 =>
      rcases p0 with ⟨tid0, plan0⟩
      have hp := pushShiftedLoop_spec (fun j => val plan0.cached.flatRanks j) plan0.shift I.n (initCap, 0)
      refine ⟨by simp only [acc0, hsh]; rw [hp.1, hemp, Nat.zero_add], fun j => ?_⟩
      have h1 : (match res.stageShifts with
          | [] => res.termCached.summary.rank (.inp j)
          | ⟨_, p0⟩ :: _ => p0.cached.summary.rank (.inp j) + p0.shift) = res.summary.rank (.inp j) := hinp j
      rw [hsh] at h1
      dsimp only at h1
      have h2 := hp.2.2.2 j.val j.isLt
      simp only [hemp, Nat.zero_add] at h2
      rw [cached_flatRank_inp plan0.cached j] at h2
      simp only [acc0, hsh]
      rw [h2]
      exact congrArg some h1
  have hbody : (∀ q, q < acc0.1.size →
        (materializeChainBody lib B res.termCached res.stageShifts acc0).1[q]? = acc0.1[q]?) ∧
      (∀ x : Fin (chainHcomp lib B stages).k,
        (materializeChainBody lib B res.termCached res.stageShifts acc0).1[acc0.1.size + x.val]? =
          some (res.summary.rank (.mid x))) ∧
      (∀ o : Fin O.n,
        (materializeChainBody lib B res.termCached res.stageShifts acc0).1[acc0.1.size + (chainHcomp lib B stages).k + o.val]? =
          some (res.summary.rank (.out o))) :=
    materializeChainBody_eq_certRank lib hff B maskTerm (emptyMemo lib) stages acc0
  unfold materializeChainRanksCounted flatNode
  dsimp only
  change (materializeChainBody lib B res.termCached res.stageShifts acc0).1[idx.val]? = _
  by_cases h1 : idx.val < I.n
  · simp only [h1, ↓reduceDIte]
    rw [hbody.1 idx.val (by omega), hacc0.2 ⟨idx.val, h1⟩]
  · by_cases h2 : idx.val < I.n + (chainHcomp lib B stages).k
    · simp only [h1, h2, ↓reduceDIte]
      let x : Fin (chainHcomp lib B stages).k := ⟨idx.val - I.n, by omega⟩
      have heq : acc0.1.size + x.val = idx.val := by simp [x, hacc0.1]; omega
      have hmem := hbody.2.1 x
      rw [heq] at hmem
      exact hmem
    · simp only [h1, h2, ↓reduceDIte]
      let o : Fin O.n := ⟨idx.val - (I.n + (chainHcomp lib B stages).k), by
        have := idx.isLt; unfold sysNodeCount at this; omega⟩
      have heq : acc0.1.size + (chainHcomp lib B stages).k + o.val = idx.val := by
        simp [o, hacc0.1]; omega
      have hmem := hbody.2.2 o
      rw [heq] at hmem
      exact hmem

/-! ## Part 3: Concrete Witnesses & `#tooth` Necessity Refutations -/

/-- Parametric winner-owned fast-path witness on `deepLadder k` (`n = 2k`): adding an edge
`(u, v)` out of any Even-owned vertex `u < 2k` is accepted by `fastAcceptAddedEdges` in `≤ 6`
checks (`2` checks) with zero re-solving, and the original certificate remains valid on `addEdges`. -/
theorem exLadder_fastAccept_witness (k u v : Nat) (hu : u < 2 * k) :
    let G := deepLadder k
    let C := solveParityCertifying G
    let ΔE := [(u, v)]
    fastAcceptAddedEdges G C (bounds G C) ΔE = true ∧
    (fastAcceptAddedEdgesCounted G C (bounds G C) ΔE).2 ≤ 6 ∧
    checkParitySinglePerm (addEdges G ΔE) C = true := by
  intro G C ΔE
  have hvalid : checkParitySinglePerm G C = true := solveParityCertifying_complete (deepLadder_wf k)
  have hwu : C.w u = false := (winner_iff hvalid hu).mpr (ladder_wins k hu)
  have hown : G.own u = false := by simp [G, deepLadder, ParityGame.own, hu]
  have hfast : fastAcceptAddedEdges G C (bounds G C) ΔE = true := by
    apply (fastAcceptAddedEdges_iff G C (bounds G C) ΔE).mpr
    intro e he
    rw [List.mem_singleton.mp he]
    unfold fastAcceptEdge
    by_cases hv : v < G.numVerts
    · have huG : u < G.numVerts := hu
      have h1 : (u < G.numVerts && v < G.numVerts) = true := by
        simp [huG, hv]
      simp [h1, hown, hwu]
    · have h1 : (u < G.numVerts && v < G.numVerts) = false := by
        simp [hv]
      simp [h1]
  exact ⟨hfast, fastAccept_steps_le G C (bounds G C) ΔE,
    fastAcceptAddedEdges_sound G C ΔE hvalid hfast⟩

/-- Concrete loser-owned `Legal`-accept fast-path witness (cost `6`): vertex `1` is Odd-owned
in an Even-winning region (`G.own 1 = true ≠ false = C.w 1`), and inserting a legal back-edge
`1 → 0` dominated by vertex `1`'s even priority `4` (`L[1] = 0 ≤ 0`) is accepted by
`fastAcceptAddedEdges` in exactly `6` checks with zero re-solving! -/
theorem exLoserOwned_fastAccept_witness :
    let G : ParityGame := ⟨3, #[false, true, false], #[2, 4, 4], #[0, 1, 2, 3], #[1, 2, 1]⟩
    let C : SinglePermCert := ⟨#[false, false, false], #[1, 2, 1], #[0, 1, 2]⟩
    let ΔE := [(1, 0)]
    checkParitySinglePerm G C = true ∧
    G.own 1 ≠ C.w 1 ∧
    fastAcceptAddedEdges G C (bounds G C) ΔE = true ∧
    (fastAcceptAddedEdgesCounted G C (bounds G C) ΔE).2 = 6 ∧
    checkParitySinglePerm (addEdges G ΔE) C = true := by
  decide

/-- Concrete localized bracket splice reachability witness: on a 4-vertex game where vertices `0, 1`
form a minimal closed sub-bracket `[0, 1]` dominated on the right by priority `4` at vertices `2, 3`,
inserting adversary back-edge `1 → 0` (at rank `1` with odd priority `1`):
1. Fails `fastAcceptAddedEdges`;
2. Expands via `expandBracket` to strict sub-bracket `(0, 1)`;
3. **Actually triggers Tier 2 (`spliceIntervalCertifying ... = some C'`)** without falling back;
4. Returns an accepted `C'` matching `updateParityIncremental` with `C'.win = C.win` and
   outer vertices `2, 3` completely untouched (`C'.r 2 = 2, C'.r 3 = 3, C'.move 2 = 3, C'.move 3 = 2`)! -/
theorem exBracketSplice_witness :
    let G : ParityGame :=
      ⟨4, #[false, true, false, false], #[2, 1, 4, 4], #[0, 1, 2, 3, 4], #[2, 2, 3, 2]⟩
    let C : SinglePermCert := ⟨#[false, false, false, false], #[2, 0, 3, 2], #[0, 1, 2, 3]⟩
    let ΔE := [(1, 0)]
    let G' := addEdges G ΔE
    checkParitySinglePerm G C = true ∧
    fastAcceptAddedEdges G C (bounds G C) ΔE = false ∧
    expandBracket (priorities G C) (regionLo G C false) (regionHi G C false) 0 1 = (0, 1) ∧
    ∃ C', spliceIntervalCertifying G' C (inverse G C) false 0 1 = some C' ∧
      updateParityIncremental G C (inverse G C) (bounds G C) ΔE = C' ∧
      checkParitySinglePerm G' C' = true ∧
      C'.win = C.win ∧ C'.r 2 = 2 ∧ C'.r 3 = 3 ∧ C'.move 2 = 3 ∧ C'.move 3 = 2 := by
  intro G C ΔE G'
  have hvalid : checkParitySinglePerm G C = true := by decide
  have hfast : fastAcceptAddedEdges G C (bounds G C) ΔE = false := by decide
  have hexp : expandBracket (priorities G C) (regionLo G C false) (regionHi G C false) 0 1 = (0, 1) := by
    decide
  let subGame := buildBracketSubGame G' C (inverse G C) false 0 1
  have hsubOk : checkParitySinglePerm subGame (solveParityCertifying subGame) = true :=
    solveParityCertifying_complete (buildBracketSubGame_wf G' C (inverse G C) false 0 1)
  have hsubVerts : subGame.numVerts = 3 := buildBracketSubGame_numVerts G' C (inverse G C) false 0 1
  have hsubAdj0 : subGame.adj 0 = [2] := by decide
  have hsubAdj1 : subGame.adj 1 = [2, 0] := by decide
  have hsubAdj2 : subGame.adj 2 = [] := by decide
  have hsubOwn0 : subGame.own 0 = false := by decide
  have hsubOwn1 : subGame.own 1 = true := by decide
  have hsubOwn2 : subGame.own 2 = true := by decide
  -- Prove symbolically that all 3 vertices of `subGame` win for Even (no infinite play exists!).
  have hwins : ∀ v, v < 3 → Wins subGame false v := by
    intro v hv
    refine ⟨fun _ => 2, fun u => u < 3, hv, fun _ h => hsubVerts.symm ▸ h, ?_, ?_, ?_⟩
    · intro u hu ho
      have hcases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [hsubAdj0]; exact List.mem_singleton_self 2
      · rw [hsubOwn1] at ho; cases ho
      · rw [hsubOwn2] at ho; cases ho
    · intro u w hu hw ho
      have hcases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · have hw2 := ho hsubOwn0; dsimp only at hw2; omega
      · rw [hsubAdj1] at hw
        rcases List.mem_cons.mp hw with rfl | h2
        · omega
        · rw [List.mem_singleton.mp h2]; omega
      · rw [hsubAdj2] at hw; cases hw
    · intro π hinit hst _ _
      exfalso
      -- Any play from `< 3` hits `2` within 2 steps and cannot step out of `2` (`adj 2 = []`)!
      have hstep2 : ∀ t, π t = 2 → False := by
        intro t ht
        have he := (hst t).1
        rw [ht, hsubAdj2] at he; cases he
      have hstep0 : ∀ t, π t = 0 → π (t + 1) = 2 := by
        intro t ht
        exact (hst t).2 (by rw [ht]; exact hsubOwn0)
      have h0lt : π 0 < 3 := hinit ▸ hv
      have hcases0 : π 0 = 0 ∨ π 0 = 1 ∨ π 0 = 2 := by omega
      rcases hcases0 with h0 | h1 | h2
      · exact hstep2 1 (hstep0 0 h0)
      · have he := (hst 0).1
        rw [h1, hsubAdj1] at he
        rcases List.mem_cons.mp he with h2' | h0'
        · exact hstep2 1 h2'
        · exact hstep2 2 (hstep0 1 (List.mem_singleton.mp h0'))
      · exact hstep2 0 h2
  have hallKeep : ((List.range 3).all fun i => (solveParityCertifying subGame).w i == false) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hlt : i < 3 := List.mem_range.mp hi
    have hw : (solveParityCertifying subGame).w i = false :=
      (winner_iff hsubOk (by rw [hsubVerts]; exact hlt)).mpr (hwins i hlt)
    simp [hw]
  have hsplSome : (spliceIntervalCertifying G' C (inverse G C) false 0 1).isSome = true := by
    unfold spliceIntervalCertifying
    dsimp only
    change (if ((List.range 3).all fun i => (solveParityCertifying subGame).w i == false) then some _ else none).isSome = true
    rw [ite_eq_left hallKeep]
    rfl
  cases hspl : spliceIntervalCertifying G' C (inverse G C) false 0 1 with
  | none => rw [hspl] at hsplSome; cases hsplSome
  | some C' =>
    have hcb : ClosedBracket (priorities G C) (regionLo G C false) (regionHi G C false) 0 1 := by
      have h := expandBracket_spec (priorities G C) (rLo := regionLo G C false) (rHi := regionHi G C false)
        (s := 0) (t := 1) (by decide) (by decide) (by decide) (by decide)
      rw [hexp] at h; exact h.1
    have hcov : ∀ e ∈ ΔE, fastAcceptEdge G C (bounds G C) e = false →
        e.1 < G.numVerts ∧ e.2 < G.numVerts ∧ 0 ≤ C.r e.1 ∧ C.r e.1 ≤ 1 ∧ 0 ≤ C.r e.2 ∧ C.r e.2 ≤ 1 := by
      intro e he _
      rw [List.mem_singleton.mp he]; decide
    obtain ⟨hacc', hwin', hout'⟩ := spliceIntervalCertifying_sound G C ΔE false 0 1 hvalid hcb hcov hspl
    have hupd : updateParityIncremental G C (inverse G C) (bounds G C) ΔE = C' := by
      unfold updateParityIncremental updateParityIncrementalOn
      rw [ite_eq_right (by rw [hfast]; decide)]
      dsimp only
      have hbad : (ΔE.filter fun e => !(fastAcceptEdge G C (bounds G C) e)) = [(1, 0)] := by decide
      rw [hbad]
      dsimp only
      have hsp : spanBadEdges C (C.w 1) [(1, 0)] = some (0, 1) := by decide
      rw [hsp]
      dsimp only
      have hPrio : (Array.ofFn fun i : Fin G.numVerts => G.pr (val (inverse G C) i.val)) = priorities G C := rfl
      rw [hPrio]
      have hgd : (regionLo G C (C.w 1) ≤ 0 && 0 ≤ 1 && 1 < regionHi G C (C.w 1) &&
          regionHi G C (C.w 1) ≤ (priorities G C).size) = true := by decide
      rw [ite_eq_left hgd]
      have hw1 : C.w 1 = false := by decide
      rw [hw1, hexp]
      dsimp only
      change (match spliceIntervalCertifying G' C (inverse G C) false 0 1 with | some x => x | none => _) = C'
      rw [hspl]
    have h2 := hout' 2 (by decide) (by decide)
    have h3 := hout' 3 (by decide) (by decide)
    exact ⟨hvalid, hfast, hexp, C', rfl, hupd, hacc', hwin',
      h2.1.trans (by decide), h3.1.trans (by decide), h2.2.trans (by decide), h3.2.trans (by decide)⟩

/-- A 2-port pipeline stage template `exPipeStage : I ↛ I` (Even-owned port 0 of priority 2,
Odd-owned port 1 of priority 1, 2 internal states) wired feed-forward: lane 0 loops on even
priority 2 (Even-winning), lane 1 loops on odd priority 1 (Odd-winning). -/
def exPipePort : PortSig where
  n := 2
  prio := fun i => if i.val = 0 then 2 else 1
  owner := fun i => i.val == 1

def exPipeStage : OpenParitySys exPipePort exPipePort where
  k := 2
  intPrio := fun x => if x.val = 0 then 2 else 1
  intOwner := fun x => x.val == 1
  edge := fun u v =>
    match u, v with
    | .inp i, .mid x => decide (i.val = x.val)
    | .mid x, .out o => decide (x.val = o.val)
    | .mid ⟨0, _⟩, .mid ⟨0, _⟩ => true
    | .mid ⟨1, _⟩, .mid ⟨1, _⟩ => true
    | _, _ => false

theorem exPipeStage_ff : FeedForward exPipeStage := by
  intro j v; cases v <;> rfl

theorem exPipeLib_ff : ∀ tid : Fin (#[exPipeStage]).size, FeedForward (#[exPipeStage])[tid.val] :=
  fun tid => by
    have hlt : tid.val < 1 := tid.isLt
    have hz : tid.val = 0 := by omega
    simpa [hz] using exPipeStage_ff

/-- Terminal closing module `exPipeTerm : exPipePort ↛ emptyPort`: port 0 loops on even priority 2
(Even wins); port 1 loops on odd priority 1 (Odd wins). -/
def exPipeTerm : OpenParitySys exPipePort emptyPort where
  k := 0
  intPrio := Fin.elim0
  intOwner := Fin.elim0
  edge := fun u v =>
    match u, v with
    | .inp i, .inp j => decide (i = j)
    | _, _ => false

/-- Concrete 10-stage clone-chain witness: solves a 10-stage chain (`42` total nodes) with
two-sided exact `BothSidedOpenCert`, `≤ 4` (`2^2`) template solves, `42` linear flat-array
rank-materialization steps, AND proves the exact winning bits on both input ports
(`W (.inp 0) = true`, `W (.inp 1) = false`, `maskIn = 1#2`) — impossible for any trivial stub! -/
theorem exModularCloneChain10_witness :
    let stages := List.replicate 10 ⟨0, Nat.zero_lt_one⟩
    let res := solveModularChainCertifying #[exPipeStage] exPipeLib_ff exPipeTerm (0#0) stages
    BothSidedOpenCert (chainHcomp #[exPipeStage] exPipeTerm stages)
      res.summary.W res.summary.σ res.summary.rank res.summary.σOdd res.summary.rankOdd ∧
    res.templateSolves ≤ 4 ∧
    (materializeChainRanksCounted #[exPipeStage] exPipeTerm res).2 = 42 ∧
    res.summary.W (.inp ⟨0, by decide⟩) = true ∧
    res.summary.W (.inp ⟨1, by decide⟩) = false := by
  intro stages res
  have hboth := (modularChain_cert_valid #[exPipeStage] exPipeLib_ff exPipeTerm (0#0) stages).1
  have h2 : res.templateSolves ≤ 4 := by
    have hb := modularChain_memo_bound #[exPipeStage] exPipeLib_ff exPipeTerm (0#0) stages
    have h4 : (#[exPipeStage]).size * 2 ^ exPipePort.n = 4 := rfl
    exact h4 ▸ hb
  have h3 : (materializeChainRanksCounted #[exPipeStage] exPipeTerm res).2 = 42 := by
    have hlin := (modularChain_pasting_linear #[exPipeStage] exPipeLib_ff exPipeTerm (0#0) stages).2
    have hcnt := cloneChain_nodeCount exPipeStage exPipeTerm 10
    have h42 : 10 * (exPipeStage.k + exPipePort.n) + (exPipePort.n + exPipeTerm.k + emptyPort.n) = 42 := rfl
    exact (hlin.trans hcnt).trans h42
  -- Prove exact winning bits directly from `BothSidedOpenCert` on the first stage's self-loops!
  let M10 := chainHcomp #[exPipeStage] exPipeTerm stages
  let inp0 : Node exPipePort emptyPort M10.k := .inp ⟨0, by decide⟩
  let inp1 : Node exPipePort emptyPort M10.k := .inp ⟨1, by decide⟩
  let mid0 : Node exPipePort emptyPort M10.k := .mid ⟨0, by decide⟩
  let mid1 : Node exPipePort emptyPort M10.k := .mid ⟨1, by decide⟩
  have hW0 : res.summary.W inp0 = true := by
    cases h0 : res.summary.W inp0
    · exfalso
      have he0 : M10.edge inp0 mid0 = true := by decide
      have hm0 : res.summary.W mid0 = false :=
        hboth.2.even_closed inp0 mid0 h0 rfl (by decide) he0
      have hloop : M10.edge mid0 mid0 = true := by decide
      have hprog := hboth.2.even_progress mid0 mid0 hm0 rfl (by decide) hloop
      rcases hprog with hlt | ⟨_, hodd, _⟩
      · omega
      · have hpr : M10.prio mid0 = 2 := by decide
        rw [hpr] at hodd; omega
    · rfl
  have hW1 : res.summary.W inp1 = false := by
    cases h1 : res.summary.W inp1
    · rfl
    · exfalso
      have he1 : M10.edge inp1 mid1 = true := by decide
      have hm1 : res.summary.W mid1 = true :=
        hboth.1.odd_closed inp1 mid1 h1 rfl (by decide) he1
      have hloop : M10.edge mid1 mid1 = true := by decide
      have hprog := hboth.1.odd_progress mid1 mid1 hm1 rfl (by decide) hloop
      rcases hprog with hlt | ⟨_, hev, _⟩
      · omega
      · have hpr : M10.prio mid1 = 1 := by decide
        rw [hpr] at hev; omega
  exact ⟨hboth, h2, h3, hW0, hW1⟩

/-- **Necessity of Loser-Owned Edge Check on Fast-Path (`#tooth`)**:
Skipping the `Legal` test on an inserted edge `(u, v)` from a loser-owned vertex (`owner u ≠ C.w u`)
falsely keeps an Even certificate even when the added edge creates an odd winning self-loop! -/
#tooth fastAccept_loser_check_necessary :
    let G : ParityGame := ⟨2, #[true, false], #[1, 2], #[0, 1, 2], #[1, 1]⟩
    let C : SinglePermCert := ⟨#[false, false], #[0, 1], #[0, 1]⟩
    let ΔE := [(0, 0)]
    checkParitySinglePerm G C = true ∧
    G.own 0 ≠ C.w 0 ∧
    fastAcceptAddedEdges G C (bounds G C) ΔE = false ∧
    checkParitySinglePerm (addEdges G ΔE) C = false := by
  decide

/-- **Necessity of the Right Barrier in `ClosedBracket` (`#tooth`)**:
On priorities `A = #[6, 2, 4]`, the unclosed interval `[0, 1]` violates `right_barrier`
(`val A 0 = 6 > 4 = val A 2`). Swapping ranks `0` and `1` (producing `A' = #[2, 6, 4]`)
breaks the existing valid back-edge `2 → 1` (`prio 2 = 4` dominated `[1, 2] = [2, 4]` before,
but after permuting `[0, 1]` vertex `1` moves to rank `0` and the back-edge crosses priority `6`!)! -/
#tooth unclosed_bracket_breaks_outer_backedge :
    let G : ParityGame := ⟨3, #[false, false, false], #[6, 2, 4], #[0, 1, 2, 3], #[1, 2, 1]⟩
    let C : SinglePermCert := ⟨#[false, false, false], #[1, 2, 1], #[0, 1, 2]⟩
    let Cswapped : SinglePermCert := ⟨#[false, false, false], #[1, 2, 1], #[1, 0, 2]⟩
    checkParitySinglePerm G C = true ∧
    val (priorities G C) 2 < val (priorities G C) 0 ∧
    checkParitySinglePerm G Cswapped = false := by
  decide

/-- **Two-Sided Exactness Refutes Trivial `W := false` Stub (`#tooth`)**:
While a vacuous `W := fun _ => false` satisfies one-sided `OpenParityCert exPipeTerm`,
it is **provably rejected** by `OddOpenParityCert` because Even-owned port 0 has an
even-priority self-loop (`prio = 2`) that cannot be certified as Odd-winning! -/
#tooth stub_W_false_rejected_by_oddCert :
    OpenParityCert exPipeTerm (fun _ => false) id (fun _ => 0) ∧
    ¬ ∃ σO rankO, OddOpenParityCert exPipeTerm (fun _ => false) σO rankO := by
  refine ⟨⟨(fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩, ?_⟩
  rintro ⟨σO, rankO, hc⟩
  let u0 : Node exPipePort emptyPort exPipeTerm.k := .inp ⟨0, by decide⟩
  have hprog := hc.even_progress u0 u0 rfl rfl (by decide) (by decide)
  rcases hprog with hlt | ⟨_, hodd, _⟩
  · omega
  · have hpr : exPipeTerm.prio u0 = 2 := by decide
    rw [hpr] at hodd; omega

#assert_std_axioms
  addEdges_wf addEdges_numVerts addEdges_own addEdges_pr addEdges_adj_iff addEdges_spec
  fastAccept_steps_le fastAcceptAddedEdges_iff fastAccept_extension_sound
  fastAcceptAddedEdges_sound evenCount_le_numVerts
  ClosedBracket.of_box ClosedBracket.no_interior_barrier ClosedBracket.no_left_exit
  expandBracket_spec spliceIntervalCertifying_extension_sound spliceIntervalCertifying_sound
  updateParityIncrementalOn_complete updateParityIncremental_complete
  updateIndexedIncremental_complete
  mem_allNodes allNodes_nodup allNodes_length
  OddOpenParityCert.toDual oddCert_hcomp_linear oddCert_no_even_limsup
  chainNodeCount_eq_sysNodeCount cloneChain_nodeCount
  modularChain_cert_valid modularChain_memo_bound cloneChain_memo_bound
  modularChain_pasting_linear materializeChainRanks_eq_certRank
  exLadder_fastAccept_witness exLoserOwned_fastAccept_witness exBracketSplice_witness
  exPipeStage_ff exPipeLib_ff exModularCloneChain10_witness
  fastAccept_loser_check_necessary unclosed_bracket_breaks_outer_backedge
  stub_W_false_rejected_by_oddCert

end Dsig.Logic.IncrementalAndModularParity
