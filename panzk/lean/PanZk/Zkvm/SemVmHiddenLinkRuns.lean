-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenAligned
import PanZk.Zkvm.SemVmHiddenAdjacent
import PanZk.Zkvm.SemVmHiddenPointer

/-! # `PanZk.Zkvm.SemVmHiddenLinkRuns` — every link of a hiding `sem_vm` proof is checked by one of its runs

`SemVmHiddenLinks.hidden_trace_sound` takes `LinkRuns`: for each link of the trace, when it does not
hold, some run of the proof is sound. Each family of links is checked by one coprocessor, now written
as a verifier program with its bound:

* the exec links of every width some active region's records have, the arena link and the hash
  link: `PointerLinkCo` (`HiddenPointer`, `PtrRun`);
* the exec links of the other widths: the adjacent link, whose hosts hold those call ports against
  the empty public table (`exec_empty_checked`);
* each region's adjacent, static and table links: one group of `AdjacentLinkCo` (`HiddenAdjacent`,
  `AdjRun`);
* each checked aligned port: `AlignedLinkCo` (`HiddenAligned`, `AlignedRun`).

A `…Run` names the run of the proof that is the coprocessor's program and says the committed table
(the bits of the words `W`) holds the trace at the places that program reads. `linkRuns_of_runs`
assembles `LinkRuns`, and `hidden_trace_sound_of_runs` is `hidden_trace_sound` with no other
hypothesis left on the runs.
-/

namespace PanZk.Zkvm.HiddenLinkRuns

set_option autoImplicit false

open Dsig.Crypto.HiddenRun
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.HiddenAligned (ALink AHost alignedProg AlignedHolds aligned_checked)
open PanZk.Zkvm.HiddenAdjacent (AdjLink adjProg AdjHolds laneCost srcCost wts region_checked)
open PanZk.Zkvm.HiddenPointer (PtrRun pointer_checked arena_checked hash_checked)

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- Run `i` of the proof is the aligned link's verifier on a table that holds the trace's aligned ports. -/
def AlignedRun (cs : List (Co R (List R))) (X : Nat) (V : Nat → R) (T : Trace) : Prop :=
  ∃ (L : ALink) (node : Nat → R) (i : Nat) (hi : i < cs.length), cs[i].prog = alignedProg node L ∧
    cs[i].n = L.coins ∧ node 0 = zero ∧ node 1 = one ∧ NodesDistinct node 3 ∧ L.WF ∧
    ∃ Xb, (∀ h ∈ L.hosts, ∀ p ∈ h.ports,
        (h.nvals - 1 + h.stride * 2) + (p.words.length - 1 + (p.tvars - h.m) * 2) ≤ Xb) ∧
      (∀ h ∈ L.hosts, 6 + (h.m + Xb) ≤ X) ∧ AlignedHolds L V T

/-- Run `i` of the proof is the adjacent link's verifier on a table that holds the regions' static links. -/
def AdjRun (cs : List (Co R (List R))) (X : Nat) (V : Nat → R) (b : SemBook) (T : Trace) : Prop :=
  ∃ (L : AdjLink) (node : Nat → R) (i : Nat) (hi : i < cs.length), cs[i].prog = adjProg node L ∧
    cs[i].n = L.coins ∧ node 0 = zero ∧ node 1 = one ∧ NodesDistinct node 4 ∧
    (∀ G ∈ L.groups, ∀ h ∈ G.hosts, h.WF G.g) ∧
    ∃ Xg, (∀ G ∈ L.groups, laneCost G ≤ Xg ∧ ∀ h ∈ G.hosts, srcCost h ≤ Xg) ∧
      (∀ G ∈ L.groups, ((6 + L.C) + (G.pv + G.g.m) + wts G.hosts) + ((G.pv + G.g.m) * 3 + Xg) ≤ X) ∧
      AdjHolds L V b T

/-! ## The static links that fail are hosts of the region's group -/

section Members

variable (b : SemBook) (T : Trace) (t : SemSrc × List (Nat → BitVec 64))

theorem adj_mem (hbad : ¬ (adjLink t).Ok) : (adjLink t, chainOf b t.1) ∈ regionLinks b T t := by
  have hemp : ¬ (compile t.1).adjPorts.isEmpty = true := fun h =>
    hbad (Link.static_ok_of_no_ports (H := ⟨t.2, (compile t.1).adjPorts⟩) (List.isEmpty_iff.mp h))
  unfold regionLinks
  rw [ite_eq_right hemp]
  exact List.mem_append_left _ (List.mem_singleton_self _)

theorem empty_mem {W : Nat} (hW : W ∈ emptyWidths T t) : (emptyTargetLink t W, false) ∈ regionLinks b T t := by
  unfold regionLinks
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨W, hW, rfl⟩))

theorem table_mem {tp : TablePort} (htp : Effect.tread tp ∈ (compile t.1).effects) :
    (tableLink t tp, false) ∈ regionLinks b T t := by
  unfold regionLinks
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨tp, List.mem_filterMap.mpr ⟨_, htp, rfl⟩, rfl⟩)))

theorem static_mem {key : Nat × StaticAt} (hbad : ¬ (staticLink b T.tabs t key).Ok) :
    (staticLink b T.tabs t key, false) ∈ regionLinks b T t := by
  have hk : key ∈ staticKeys (compile t.1) := Classical.byContradiction fun hk =>
    hbad (Link.static_ok_of_no_ports (H := ⟨t.2, staticGroup (compile t.1) key⟩) (staticGroup_nil _ key hk))
  unfold regionLinks
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨key, hk, rfl⟩)))

end Members

/-- **A static link of a region that does not hold makes the adjacent link's run sound.** -/
theorem static_run {S : List R} (h2 : Char2 R) (hS : S.Nodup) (Q : List R → R → Bool)
    (cs : List (Co R (List R))) (X : Nat) (V : Nat → R) (hQ : ∀ x e, Q x e = true → mle V x = e) (b : SemBook)
    (hbook : LinksWF b) (T : Trace) (hsrc : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs)
    (hadj : (∃ t ∈ T.tabs, regionLinks b T t ≠ []) → AdjRun cs X V b T)
    (t : SemSrc × List (Nat → BitVec 64)) (ht : t ∈ T.tabs) (l : Link × Bool) (hl : l ∈ regionLinks b T t)
    (hwf : t.2 ≠ [] → l.1.WF) (hbad : ¬ l.1.Ok) : ∃ i, SoundRun S Q cs X i := by
  obtain ⟨L, node, i, hi, hp, hn, h0, h1, hnd, hwfL, Xg, hXg, hX, hold⟩ := hadj ⟨t, ht, List.ne_nil_of_mem hl⟩
  have hne : t.2 ≠ [] := by
    obtain ⟨ports, C, σ, entry, he⟩ := regionLinks_static b T t l hl
    rw [he] at hbad
    obtain ⟨_, _, u, hu, _, _⟩ := Link.static_not_ok hbad
    exact ne_nil_of_lt hu
  exact region_checked h2 hS node h0 h1 hnd L V b T hQ hwfL cs i hi hp hn hXg hX hbook hsrc hold t ht hne l hl
    (hwf hne) hbad

/-- **An exec link whose width no active region's records have is checked by the adjacent run.** The
prover builds no pointer link for such a width: `adjacent_co` checks its call ports against the
empty public table (`emptyTargetLink`), where no enabled port holds. -/
theorem exec_empty_checked {S : List R} (h2 : Char2 R) (hS : S.Nodup) (Q : List R → R → Bool)
    (cs : List (Co R (List R))) (X : Nat) (V : Nat → R) (hQ : ∀ x e, Q x e = true → mle V x = e) (b : SemBook)
    (hbook : LinksWF b) (T : Trace) (hsrc : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs)
    (hadj : (∃ t ∈ T.tabs, regionLinks b T t ≠ []) → AdjRun cs X V b T) (W' : Nat)
    (hemp : execParts T.tabs W' = []) : Checked S Q cs X (execLink T W').Ok := by
  intro hbad
  obtain ⟨t, ht, hW, hwf, hbad'⟩ := exec_empty_bad T W' (List.isEmpty_iff.mpr hemp) hbad
  exact static_run h2 hS Q cs X V hQ b hbook T hsrc hadj t ht _ (empty_mem b T t hW) (fun _ => hwf) hbad'

/-- **Every link of the trace is checked by a run of the proof**, when the proof's runs are the
link coprocessors' verifiers on a table that holds the trace. A run is asked for exactly where
`sem_vm.rs` builds one: a pointer link of width `W'` when some region calls at that width and some
active region has records of it, the adjacent link when some region has a static link, the aligned
link when some region has a checked aligned port. -/
theorem linkRuns_of_runs {S : List R} (h2 : Char2 R) (hS : S.Nodup) (Q : List R → R → Bool)
    (cs : List (Co R (List R))) (X : Nat) (W : Nat → Nat)
    (hQ : ∀ x e, Q x e = true → mle (Dsig.Piop.PointerLink.One.bits W) x = e) (b : SemBook) (hbook : LinksWF b)
    (T : Trace) (hsrc : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs)
    (hexec : ∀ W', (execLink T W').hosts ≠ [] → execParts T.tabs W' ≠ [] → PtrRun Q cs X W (execLink T W'))
    (harena : (arenaLink T).hosts ≠ [] → PtrRun Q cs X W (arenaLink T))
    (hhash : (hashLink T).hosts ≠ [] → PtrRun Q cs X W (hashLink T))
    (hadj : (∃ t ∈ T.tabs, regionLinks b T t ≠ []) → AdjRun cs X (Dsig.Piop.PointerLink.One.bits W) b T)
    (hal : (∃ t ∈ T.tabs, ∃ p ∈ (compile t.1).alignedPorts, ¬ isPerm p) →
      AlignedRun cs X (Dsig.Piop.PointerLink.One.bits W) T) :
    LinkRuns S Q cs X b T := by
  have hst := static_run h2 hS Q cs X _ hQ b hbook T hsrc hadj
  exact {
    exec := fun W' => by
      by_cases hp : execParts T.tabs W' = []
      · exact exec_empty_checked h2 hS Q cs X _ hQ b hbook T hsrc hadj W' hp
      · by_cases hh : (execLink T W').hosts = []
        · exact fun hbad => absurd (Link.ok_of_no_hosts hh) hbad
        · exact pointer_checked h2 hS Q cs X W hQ _ (execLink_wf T W') (hexec W' hh hp)
    arena := arena_checked h2 hS Q cs X W hQ T harena
    hash := hash_checked h2 hS Q cs X W hQ b hbook T hsrc hhash
    adj := fun t ht hbad => hst t ht _ (adj_mem b T t hbad)
      (fun hne => adjLink_wf b hbook t fun _ => src_of_lanes hsrc ht hne) hbad
    static := fun t ht key hbad => by
      obtain ⟨p, hp, _, _, _, _⟩ := Link.static_not_ok (H := ⟨t.2, staticGroup (compile t.1) key⟩) hbad
      exact hst t ht _ (static_mem b T t hbad)
        (fun hne => staticLink_wf b hbook T.tabs hsrc t ht key (List.getElem_mem hp) hne) hbad
    table := fun t ht tp htp hbad => hst t ht _ (table_mem b T t htp)
      (fun hne => tableLink_wf b hbook t (src_of_lanes hsrc ht hne) tp htp) hbad
    aligned := fun t ht p hp hperm => by
      obtain ⟨La, na, ia, hia, hpa, hna, ha0, ha1, hand, hawf, Xb, hXb, hXa, hold⟩ := hal ⟨t, ht, p, hp, hperm⟩
      exact aligned_checked h2 hS na ha0 ha1 hand La _ T hQ hawf cs ia hia hpa hna hXb hXa hold t ht p hp hperm }

/-- **A hiding `sem_vm` proof whose runs are the link coprocessors' verifiers**: the trace is in the
book's semantics, or the hiding verifier accepts the runs on at most `(X + 1) / |S|` of their coins. -/
theorem hidden_trace_sound_of_runs (S : List R) (hS : S.Nodup) (h2 : Char2 R) (b : SemBook)
    (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64) (hbook : LinksWF b) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (Q : List R → R → Bool) (cs : List (Co R (List R))) (X : Nat) (W : Nat → Nat)
    (hQ : ∀ x e, Q x e = true → mle (Dsig.Piop.PointerLink.One.bits W) x = e)
    (hexec : ∀ W', (execLink T W').hosts ≠ [] → execParts T.tabs W' ≠ [] → PtrRun Q cs X W (execLink T W'))
    (harena : (arenaLink T).hosts ≠ [] → PtrRun Q cs X W (arenaLink T))
    (hhash : (hashLink T).hosts ≠ [] → PtrRun Q cs X W (hashLink T))
    (hadj : (∃ t ∈ T.tabs, regionLinks b T t ≠ []) → AdjRun cs X (Dsig.Piop.PointerLink.One.bits W) b T)
    (hal : (∃ t ∈ T.tabs, ∃ p ∈ (compile t.1).alignedPorts, ¬ isPerm p) →
      AlignedRun cs X (Dsig.Piop.PointerLink.One.bits W) T)
    (bank : Nat → R) (A : List R → Adv R) :
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem b (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem b (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ((tuples S (Co.total cs)).filter (chainAccepts Q bank A cs [])).length * S.length
      ≤ (X + 1) * S.length ^ Co.total cs :=
  hidden_trace_sound S hS b hcost T hSat Q cs X
    (linkRuns_of_runs h2 hS Q cs X W hQ b hbook T (fun l hl => (hSat l hl).1) hexec harena hhash hadj hal) bank A

#assert_std_axioms static_run exec_empty_checked linkRuns_of_runs hidden_trace_sound_of_runs

end PanZk.Zkvm.HiddenLinkRuns
