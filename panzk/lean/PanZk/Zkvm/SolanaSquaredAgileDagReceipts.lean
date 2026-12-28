-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileDagRuns

/-!
# Export counts and child statements of the DAG actually invoked

Count the exports in the ordered lists committed by earlier children.
Both lengths are packed into 32 bits, so even at the last shard the rolling
count agrees with the natural sum. Table addresses still use word arithmetic.
Imports can still refer to earlier slots of the current shard.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag

open PanZk.Zkvm.SemVmRegionsEmit hiding Port
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmField192
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (Nm comp asked B)
open PanZk.ZkLean.SemVmBook (Sponge64 Block64)
open PanZk.ZkLean (Expr)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sp : SpongeRel} {r : SRec}

open PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound
open PanZk.ZkLean.HolographicEnv
open PanZk.Zkvm.TransparentDuplex (realSponge)

/-- Count exports, including repeated commitments, in the exact list used
for the root. No distinctness or schema check is presumed. -/
theorem export_count {gh exp arr cnt next : Word} {i k : Nat} {acc fin : BusAcc}
    (walk : PortWalk H Q mem gh exp arr i k cnt acc next fin) :
    next = cnt + w64 (Shards.exports (portsFrom H mem arr i k)).length := by
  induction k generalizing i cnt acc with
  | zero => simpa [portsFrom, Shards.exports, w64] using walk.1
  | succ k ih =>
    rw [PortWalk] at walk
    rw [ih walk.2, portsFrom, advanceExports]
    dsimp only
    cases (mem (portPtr mem arr (BitVec.ofNat 64 i))).1.getLsbD 0 <;>
      simp [Shards.exports, w64, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm (1#64)]

/-- Number of exported slots in shards with index strictly below j. -/
def prefixExports (H : Sponge64) (mem : Heap) (arr : Word) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let h := recAt mem (shardPtr arr (w64 j))
    prefixExports H mem arr j + (Shards.exports (agilePorts H mem h.b h.c)).length

theorem prefix_bound (H : Sponge64) (mem : Heap) (arr : Word) (j : Nat) :
    prefixExports H mem arr j ≤ j * 2^32 := by
  induction j with
  | zero => simp [prefixExports]
  | succ j ih =>
    let h := recAt mem (shardPtr arr (w64 j))
    have le : (Shards.exports (agilePorts H mem h.b h.c)).length ≤
        (agilePorts H mem h.b h.c).length := by
      rw [Shards.exports, List.length_map]
      exact List.length_filter_le _ _
    rw [agilePorts_length] at le
    rw [prefixExports, Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.le_trans le (Nat.le_of_lt (lo32_lt _)))

def carried (H : Sponge64) (mem : Heap) (arr : Word) (j : Nat) : Word :=
  w64 (prefixExports H mem arr j)

theorem carried_exact (H : Sponge64) (mem : Heap) (head : Word) {j : Nat}
    (le : j ≤ sizeOfHead mem head) :
    let arr := (recAt mem head).a
    (carried H mem arr j).toNat = prefixExports H mem arr j := by
  have small : sizeOfHead mem head < 2^32 := by
    rw [head_size]
    exact Nat.mod_lt _ (by decide)
  have bound := prefix_bound H mem (recAt mem head).a j
  simp only [carried, w64, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  omega

/-- Expose both the call and its checked slots, including the zero-port
fast path, with a deterministic next count. -/
theorem shard_execution {c : Config} {arr next : Word} {j : Nat} {acc : BusAcc}
    (hs : IsComp (comp H) (asked Q) sp)
    (s : Shard H Q mem sp c arr (w64 j) (carried H mem arr j) next acc) :
    let p := shardPtr arr (w64 j)
    let h := recAt mem p
    next = carried H mem arr (j+1) ∧
      Ports mem sp (p + 2#64) c.info.d (carried H mem arr j) h.b h.c acc next ∧
      PortWalk H Q mem (p + 2#64) c.info.d h.b 0 (lo32 h.c).toNat
        (carried H mem arr j) zeroAcc next acc ∧
      acc = busFold H mem h.b 0 (lo32 h.c).toNat zeroAcc := by
  let p := shardPtr arr (w64 j)
  let h := recAt mem p
  have walk : PortWalk H Q mem (p + 2#64) c.info.d h.b 0 (lo32 h.c).toNat
      (carried H mem arr j) zeroAcc next acc := s.1.checked hs
  refine ⟨?_, s.1, walk, (PortWalk.fold walk).1⟩
  rw [export_count walk]
  simp only [carried, prefixExports, w64, BitVec.ofNat_add, agilePorts, h, p]

theorem Walk.prefix {c : Config} {arr prior : Word} {size i : Nat}
    (walk : Walk H Q mem sp c arr size i prior) (hs : IsComp (comp H) (asked Q) sp)
    (start : prior = carried H mem arr i) :
    ∀ j, i ≤ j → j < size → ∃ acc, Shard H Q mem sp c arr (w64 j)
      (carried H mem arr j) (carried H mem arr (j+1)) acc := by
  induction walk with
  | @last i prev next acc stop shard _ =>
    intro j lo hi
    have eq : j = i := by omega
    subst j prev
    exact ⟨acc, (shard_execution hs shard).1 ▸ shard⟩
  | @more i prev next acc shard _ ih =>
    subst prev
    have step := (shard_execution hs shard).1
    intro j lo hi
    by_cases same : j = i
    · subst j
      exact ⟨acc, step ▸ shard⟩
    exact ih step j (by omega) hi

#assert_std_axioms export_count prefix_bound carried_exact shard_execution Walk.prefix

/-- Decode the schema and all six commitment words at the table address
the VM uses. Aliasing of addresses does not change a read in this heap. -/
def tableExport (mem : Heap) (exp index : Word) : Port :=
  let e := exp + (index <<< 2)
  ⟨false, (mem e).1, ⟨readHash4 mem (e + 2#64), (mem e).2, (mem (e ^^^ 1#64)).1⟩⟩

/-- A matching export must occur strictly earlier in slot order. The prefix
includes slots before the import within the current shard. -/
def PriorExports (old ps : List Port) : Prop :=
  ∀ (front : List Port) (p : Port) (tail : List Port), ps = front ++ (p :: tail) →
    p.importing = true → (⟨false, p.schema, p.commit⟩ : Port) ∈ old ++ front

theorem port_sources {gh exp arr cnt next : Word} {i k : Nat} {acc fin : BusAcc}
    (walk : PortWalk H Q mem gh exp arr i k cnt acc next fin)
    (old : List Port)
    (read : ∀ j : Word, j.toNat < cnt.toNat → tableExport mem exp j ∈ old) :
    let ps := portsFrom H mem arr i k
    PriorExports old ps ∧
    ∀ j : Word, j.toNat < next.toNat → tableExport mem exp j ∈ old ++ ps := by
  induction k generalizing old i cnt acc with
  | zero =>
    have eq := walk.1
    subst next
    exact ⟨by simp [portsFrom, PriorExports], by simpa [portsFrom] using read⟩
  | succ k ih =>
    rw [PortWalk] at walk
    obtain ⟨visit, rest⟩ := walk
    let ptr := portPtr mem arr (w64 i)
    let p : Port := ⟨(mem ptr).1.getLsbD 0, (mem ptr).2, portCommit H mem ptr⟩
    let idx := (mem (ptr + 6#64)).1
    have tab := visit.table
    obtain ⟨lt, schema, high4, high5, low⟩ := tab
    have atIndex : tableExport mem exp (if p.importing then idx else cnt) =
        ⟨false, p.schema, p.commit⟩ := by
      unfold tableExport
      dsimp only
      rw [PanZk.ZkLean.HolographicEnv.Port.mk.injEq]
      refine ⟨rfl, schema, ?_⟩
      conv => rhs; change Digest48.mk p.commit.lo p.commit.w4 p.commit.w5
      rw [Digest48.mk.injEq]
      exact ⟨low, high4, high5⟩
    have nextRead (j : Word) (hj : j.toNat < (advanceExports mem ptr cnt).toNat) :
        tableExport mem exp j ∈ old ++ [p] := by
      by_cases before : j.toNat < cnt.toNat
      · exact List.mem_append_left _ (read j before)
      have isExport : p.importing = false := by
        unfold advanceExports at hj
        split at hj
        · assumption
        · exact False.elim (before hj)
      have inc : advanceExports mem ptr cnt = cnt + 1#64 := ite_eq_left isExport
      rw [inc] at hj
      have bound : (cnt + 1#64).toNat ≤ cnt.toNat + 1 := by
        rw [BitVec.toNat_add]
        exact Nat.mod_le _ _
      have same : j = cnt := BitVec.eq_of_toNat_eq (by omega)
      rw [isExport] at atIndex
      subst j
      apply List.mem_append_right
      rw [List.mem_singleton]
      exact atIndex.trans (by rw [← isExport])
    obtain ⟨matchesTail, finalRead⟩ := ih rest (old ++ [p]) nextRead
    change PriorExports old (p :: portsFrom H mem arr (i+1) k) ∧
      ∀ j : Word, j.toNat < next.toNat →
        tableExport mem exp j ∈ old ++ (p :: portsFrom H mem arr (i+1) k)
    refine ⟨?_, by simpa [List.append_assoc] using finalRead⟩
    intro front slot tail split imp
    cases front with
    | nil =>
      have same := (List.cons.inj split).1
      subst slot
      have cell := read idx (lt imp)
      simp only [imp, ite_true] at atIndex
      simpa [atIndex] using cell
    | cons q qs =>
      obtain ⟨rfl, eq⟩ := List.cons.inj split
      simpa [List.append_assoc] using matchesTail qs slot tail eq imp

def slots (H : Sponge64) (mem : Heap) (arr : Word) (j : Nat) : List Port :=
  let h := recAt mem (shardPtr arr (w64 j))
  agilePorts H mem h.b h.c

def earlierSlots (H : Sponge64) (mem : Heap) (arr : Word) : Nat → List Port
  | 0 => []
  | j+1 => earlierSlots H mem arr j ++ slots H mem arr j

/-- Derive the initial table invariant from the zero count, then propagate
it between the actual region 17 invocations in the same region 18 run. -/
theorem Walk.sources {c : Config} {arr : Word} {size : Nat}
    (walk : Walk H Q mem sp c arr size 0 0#64) (hs : IsComp (comp H) (asked Q) sp) :
    ∀ j < size, PriorExports (earlierSlots H mem arr j) (slots H mem arr j) := by
  have read (j : Nat) (le : j ≤ size) :
      ∀ x : Word, x.toNat < (carried H mem arr j).toNat →
        tableExport mem c.info.d x ∈ earlierSlots H mem arr j := by
    induction j with
    | zero => simp [carried, prefixExports, w64]
    | succ j ih =>
      obtain ⟨_, s⟩ := walk.prefix hs rfl j (Nat.zero_le j) le
      exact (port_sources (shard_execution hs s).2.2.1 _ (ih (by omega))).2
  intro j lt
  obtain ⟨_, s⟩ := walk.prefix hs rfl j (Nat.zero_le j) lt
  exact (port_sources (shard_execution hs s).2.2.1 _ (read j (Nat.le_of_lt lt))).1

#assert_std_axioms port_sources Walk.sources

/-- The same registration and the same caller's heap apply to all shards.
The existential sequence in Certified can be chosen to be the computed
export prefixes, and their natural values agree even at the final return. -/
theorem entry_receipt (hs : IsComp (comp H) (asked Q) sp)
    (real : ∀ io, sp io → realSponge 12 0x1f io)
    (run : BookSem agileBook mem sp r) (reg : r.region = 19#64) (ok : r.status = 0#64)
    (kind : (B mem 1).d.toNat ∉ [1, 2, 3])
    (second : Bool) (active : second = true → (B mem 1).d ≠ 0#64)
    (d : Registration) (pin : B mem 7 = d.name) :
    let head := headAt mem second
    let goal := finalGoal mem head
    let arr := (recAt mem head).a
    let info := B mem 6
    let c := pins mem head (B mem 5) d.name goal info.a info.b info.c
    Certified H Q mem sp d head (B mem 5) info goal ∧
      (∃ args xs, Names H Q args xs ∧ args.length = arity mem second ∧
        Nm H Q goal (expression mem second xs)) ∧
      (∀ j ≤ sizeOfHead mem head, (carried H mem arr j).toNat = prefixExports H mem arr j) ∧
      (∀ j < sizeOfHead mem head, PriorExports (earlierSlots H mem arr j) (slots H mem arr j)) ∧
      ∀ j < sizeOfHead mem head, Evidence H Q mem c arr (w64 j)
        (carried H mem arr j) (carried H mem arr (j+1)) d := by
  obtain ⟨inv, named⟩ := entry_invocation hs run reg ok kind second active
  rw [pin] at inv
  obtain ⟨pos, walk⟩ := inv.walk hs
  let head := headAt mem second
  let arr := (recAt mem head).a
  let info := B mem 6
  let c := pins mem head (B mem 5) d.name (finalGoal mem head) info.a info.b info.c
  have each (j : Nat) (lt : j < sizeOfHead mem head) :
      Evidence H Q mem c arr (w64 j) (carried H mem arr j) (carried H mem arr (j+1)) d := by
    obtain ⟨_, s⟩ := walk.prefix hs rfl j (Nat.zero_le _) lt
    exact s.evidence hs real d rfl
  exact ⟨⟨pos, walk, rfl, carried H mem arr, rfl, each⟩, named, fun _ le => carried_exact H mem head le,
    walk.sources hs, each⟩

#assert_std_axioms entry_receipt

open PanZk.Zkvm.SolanaSquared.BoundStateTrace
open PanZk.Zkvm.SolanaSquared.AgileWrap (Outer Inner Room hashBlock queried trace_comp)
open PanZk.Zkvm.SolanaSquared.Fold (dgS instAt)
open PanZk.Zkvm.SolanaSquared.RvCfgWrap (compression childStatement)
open PanZk.Zkvm.TransparentMachine (IsProof)
open PanZk.Zkvm.TransparentRun (Streams)

/-- The final child's public root uses the full hash of the term named
at the final shard. Retain the earlier children and the counts they pass. -/
def CheckedHead (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sp : SpongeRel)
    (d : Registration) (er info : Dg) (second : Bool) : Prop :=
  let head := headAt mem second
  let goal := finalGoal mem head
  let arr := (recAt mem head).a
  let n := sizeOfHead mem head
  let h := recAt mem (shardPtr arr (w64 (n - 1)))
  let c := pins mem head er d.name goal info.a info.b info.c
  Certified H Q mem sp d head er info goal ∧
    (∀ j ≤ n, (carried H mem arr j).toNat = prefixExports H mem arr j) ∧
    (∀ j < n, PriorExports (earlierSlots H mem arr j) (slots H mem arr j)) ∧
    (∀ j < n, Evidence H Q mem c arr (w64 j) (carried H mem arr j) (carried H mem arr (j+1)) d) ∧
    ∃ args xs, Names H Q args xs ∧ args.length = arity mem second ∧
      Nm H Q goal (expression mem second xs) ∧
      (NameCollision mem h.a d ∨ ∃ S, Linked mem h.a d
        (Contract.dg (Shards.root H (envDigest c) info.c.toNat (agilePorts H mem h.b h.c)
          (holographicGoalHash H .empty (expression mem second xs)))) S)

/-- Start with a registered outer proof and the two trace checks. Retain
all three ways that a different opening can intervene before the DAG,
as well as each kernel descriptor collision inside it. The environment
digest is pinned by the public terms. Opening its table and replaying
kernel proofs are separate obligations. -/
theorem checked_move_receipts {outer : Outer} {parent t : Trace} {S : Streams}
    (ds : Room → Inner) (d : Registration) (id cfg er info : Dg)
    (proof : IsProof outer.child S) (check : replay outer S parent = true)
    (pin : dgS (childStatement outer.child S) instAt =
      AgileWrap.terms compression (ds .step).name (ds .upgrade).name
        (chain (comp hashBlock) (expectedTerms d id cfg er info)))
    (child : AgileWrap.checkStatement agileBook entryId
      (AgileWrap.statement (heapOf parent.arena)) t = true)
    (kind : (B (heapOf t.arena) 1).d.toNat ∉ [1, 2, 3]) :
    let m := heapOf t.arena
    let T := state entryId t
    let p := heapOf parent.arena
    let want := expectedTerms d id cfg er info
    let args := chain (comp hashBlock) want
    AgileWrap.TermsCollision p (ds .step).name (ds .upgrade).name args ∨
    AgileWrap.NameCollision p (ds (AgileWrap.roomOf p)).D ∨
    (termBlocks m ≠ want ∧ chain (comp hashBlock) (termBlocks m) = args ∧
      ChainIn (comp hashBlock) (asked (queried T)) Dg.zero (termBlocks m)) ∨
    (termBlocks m = want ∧ Certificates hashBlock (queried T) m T.spongeRel d er info ∧
      ∀ second : Bool, (second = true → (B m 1).d ≠ 0#64) →
        CheckedHead hashBlock (queried T) m T.spongeRel d er info second) := by
  rcases AgileWrap.checked_move ds _ proof check pin child with
    bad | ⟨_, bad | ⟨_, _, _, real, e⟩⟩
  · exact .inl bad
  · exact .inr (.inl bad)
  have hs := trace_comp e.checked
  have need := (entry_admission hs e.run real.region real.ok kind).1
  rcases checked_certificates e real d rfl need with bad | ⟨same, certs⟩
  · exact .inr (.inr (.inl bad))
  refine .inr (.inr (.inr ⟨same, certs, ?_⟩))
  intro second active
  simp only [termBlocks, expectedTerms, List.cons.injEq, and_true] at same
  obtain ⟨_, _, h5, h6, h7⟩ := same
  rw [← h5, ← h6]
  obtain ⟨cert, ⟨_, _, names, len, nm⟩, cnt, sources, each⟩ :=
    entry_receipt hs (hashes_ok e.checked) e.run real.region real.ok kind second active d h7
  exact ⟨cert, cnt, sources, each, _, _, names, len, nm, cert.last nm⟩

#assert_std_axioms checked_move_receipts

/-- A nonempty first shard cannot start with an import, even if the heap
already contains a matching table row. The initial export count is zero. -/
theorem first_import_refused (hs : IsComp (comp H) (asked Q) sp)
    (run : BookSem agileBook mem sp r) (reg : r.region = 19#64)
    (kind : (B mem 1).d.toNat ∉ [1, 2, 3])
    (second : Bool) (active : second = true → (B mem 1).d ≠ 0#64)
    {p : Port} {tail : List Port}
    (first : slots H mem (recAt mem (headAt mem second)).a 0 = p :: tail)
    (imp : p.importing = true) : r.status ≠ 0#64 := by
  intro ok
  have inv := (entry_invocation hs run reg ok kind second active).1
  obtain ⟨pos, walk⟩ := inv.walk hs
  have bad := walk.sources hs 0 pos [] p tail first imp
  simp [earlierSlots] at bad

#assert_std_axioms first_import_refused

end PanZk.Zkvm.SolanaSquared.Agile.Dag
