-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileDagEntry
import PanZk.Zkvm.SolanaSquaredAgileDagFinder

/-!
# The pinned goal and child statements from a checked Agile move

The two traces used by AgileWrap.checked_move give a mixed sponge and
the successful entry. A separate registration chooses the kernel descriptor.
Distinguish a different terms opening or descriptor name collision from
a checked child. The remaining replay and port obligations are separate.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmField192
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.BoundStateTrace
open PanZk.Zkvm.SolanaSquared.Contract (Nm comp asked B)
open PanZk.ZkLean.SemVmBook (Sponge64 Block64)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sp : SpongeRel}

open PanZk.ZkLean (Expr)
open PanZk.Zkvm.SolanaSquared.Contract (flat_bits flat_index)
open PanZk.Zkvm.TransparentDuplex (realSponge)

variable {id digest ports exit perm er info shape a b goal : Dg} {im cur : ImplArgs} {ptr : Word}

/-- Produce the application from the real AST and numeral openings.
The first three arguments are authenticated by the identity commitment. -/
theorem admission_names (who : Identity H Q mem id digest ports exit perm)
    (read : Opened H Q mem ptr im)
    (goalOk : Goal H Q .admits (ports :: exit :: perm :: im.args) goal) :
    ∃ xs, Names H Q (ports :: exit :: perm :: im.args) xs ∧
      Nm H Q goal (xs.foldl Expr.app K.admits.term) := by
  obtain ⟨⟨_, p, np⟩, ne, ⟨_, l, nl⟩, _⟩ := who
  obtain ⟨⟨_, c, nc⟩, ⟨_, v, nv⟩, nr, nb, ⟨_, m, nm⟩,
    ⟨_, w, nw⟩, ⟨_, i, ni⟩, ⟨_, t, nt⟩⟩ := read
  suffices ∃ xs, Names H Q (ports :: exit :: perm :: im.args) xs by
    obtain ⟨xs, names⟩ := this
    exact ⟨xs, names, goalOk.meaning names⟩
  exact ⟨_, .cons ⟨p.flat, np⟩ (.cons ⟨flat_index _, ne⟩ (.cons ⟨l.flat, nl⟩
    (.cons ⟨c.flat, nc⟩ (.cons ⟨v.flat, nv⟩ (.cons ⟨flat_index _, nr⟩ (.cons ⟨flat_bits _, nb⟩
    (.cons ⟨m.flat, nm⟩ (.cons ⟨w.flat, nw⟩ (.cons ⟨i.flat, ni⟩ (.cons ⟨t.flat, nt⟩ .nil))))))))))⟩

/-- A single sequence of counts shared by all the verified statements,
including the final shard. Counts have the VM's word arithmetic. -/
theorem Walk.counts {c : Config} {arr prior : Word} {size i : Nat}
    (walk : Walk H Q mem sp c arr size i prior) (hs : IsComp (comp H) (asked Q) sp)
    (real : ∀ io, sp io → realSponge 12 0x1f io) (d : Registration) (pin : c.shape = d.name) :
    ∃ cnt : Nat → Word, cnt i = prior ∧
      ∀ j, i ≤ j → j < size → Evidence H Q mem c arr (w64 j) (cnt j) (cnt (j+1)) d := by
  induction walk with
  | @last k p next _ stop shard _ =>
    refine ⟨fun j => if j = k then p else next, by simp, fun j lo hi => ?_⟩
    have : j = k := by omega
    subst j
    simpa using shard.evidence hs real d pin
  | @more k p next _ shard _ ih =>
    obtain ⟨cnt, first, rest⟩ := ih
    refine ⟨fun j => if j = k then p else cnt j, by simp, fun j lo hi => ?_⟩
    by_cases eq : j = k
    · subst j
      simpa [first] using shard.evidence hs real d pin
    · simp only [ite_eq_right eq, ite_eq_right (by omega : j + 1 ≠ k)]
      exact rest j (by omega) hi

def Certified (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sp : SpongeRel)
    (d : Registration) (head : Word) (er info goal : Dg) : Prop :=
  let c := pins mem head er d.name goal info.a info.b info.c
  let arr := (recAt mem head).a
  let n := sizeOfHead mem head
  0 < n ∧ Walk H Q mem sp c arr n 0 0#64 ∧ goalAt mem arr (w64 (n - 1)) = goal ∧
    ∃ cnt : Nat → Word, cnt 0 = 0#64 ∧
      ∀ j < n, Evidence H Q mem c arr (w64 j) (cnt j) (cnt (j+1)) d

theorem Request.certified {head : Word} (inv : Request mem sp head er info shape goal)
    (hs : IsComp (comp H) (asked Q) sp) (real : ∀ io, sp io → realSponge 12 0x1f io)
    (d : Registration) (pin : shape = d.name) :
    Certified H Q mem sp d head er info goal := by
  subst shape
  obtain ⟨pos, walk, last, _⟩ := Invocation.registered inv hs real d rfl
  obtain ⟨cnt, zero, each⟩ := walk.counts hs real d rfl
  exact ⟨pos, walk, last, cnt, zero, fun j => each j (Nat.zero_le j)⟩

open PanZk.ZkLean.HolographicEnv (holographicGoalHash)

/-- The final selected child binds the full digest of this very expression.
The environment data in public terms can separately be compared to an
environment table. No opening of such a table is assumed here. -/
theorem Certified.last {head : Word} {d : Registration} {expr : Expr}
    (receipt : Certified H Q mem sp d head er info goal) (name : Nm H Q goal expr) :
    let arr := (recAt mem head).a
    let i := w64 (sizeOfHead mem head - 1)
    let h := recAt mem (shardPtr arr i)
    let env := PanZk.ZkLean.SemVmBook.Digest48.mk (words er) info.a info.b
    NameCollision mem h.a d ∨ ∃ S, Linked mem h.a d
      (Contract.dg (PanZk.ZkLean.HolographicEnv.Shards.root H env info.c.toNat
        (agilePorts H mem h.b h.c) (holographicGoalHash H .empty expr))) S := by
  obtain ⟨pos, _, last, _, _, each⟩ := receipt
  have child := (each (sizeOfHead mem head - 1) (by omega)).2.2.2
  unfold expected at child
  rw [last, name.eq] at child
  exact child


theorem migration_names {code vk rounds bound : Dg} {p : Word} (old : Opened H Q mem a.a cur)
    (read : Opened H Q mem a.b im) (mig : Migration H Q mem p code vk rounds bound) :
    ∃ xs, Names H Q (code :: vk :: rounds :: bound :: changeArgs cur im) xs := by
  obtain ⟨⟨_, c, nc⟩, ⟨_, v, nv⟩, nr, nb⟩ := mig
  obtain ⟨_, _, _, _, ⟨_, m, nm⟩, ⟨_, w, nw⟩, ⟨_, i, ni⟩, _⟩ := old
  obtain ⟨_, _, _, _, ⟨_, m', nm'⟩, ⟨_, w', nw'⟩, ⟨_, i', ni'⟩, _⟩ := read
  exact ⟨_, .cons ⟨c.flat, nc⟩ (.cons ⟨v.flat, nv⟩ (.cons ⟨flat_index _, nr⟩
    (.cons ⟨flat_bits _, nb⟩ (.cons ⟨m.flat, nm⟩ (.cons ⟨w.flat, nw⟩ (.cons ⟨i.flat, ni⟩
    (.cons ⟨m'.flat, nm'⟩ (.cons ⟨w'.flat, nw'⟩ (.cons ⟨i'.flat, ni'⟩ .nil)))))))))⟩

theorem pareto_names {trans : List Dg} {ts : List Expr}
    (who : Identity H Q mem id digest ports exit perm)
    (old : Opened H Q mem a.a cur) (read : Opened H Q mem a.b im) (tr : Names H Q trans ts) :
    ∃ xs, Names H Q (paretoArgs ports cur im trans) xs := by
  obtain ⟨⟨_, p, np⟩, _⟩ := who
  obtain ⟨⟨_, c, nc⟩, ⟨_, v, nv⟩, _, _, ⟨_, m, nm⟩, ⟨_, w, nw⟩, ⟨_, i, ni⟩, _⟩ := old
  obtain ⟨⟨_, c', nc'⟩, ⟨_, v', nv'⟩, _, _, ⟨_, m', nm'⟩, ⟨_, w', nw'⟩, ⟨_, i', ni'⟩, _⟩ := read
  exact ⟨_, .cons ⟨p.flat, np⟩ (.cons ⟨c.flat, nc⟩ (.cons ⟨v.flat, nv⟩
    (.cons ⟨m.flat, nm⟩ (.cons ⟨w.flat, nw⟩ (.cons ⟨i.flat, ni⟩ (.cons ⟨c'.flat, nc'⟩
    (.cons ⟨v'.flat, nv'⟩ (.cons ⟨m'.flat, nm'⟩ (.cons ⟨w'.flat, nw'⟩ (.cons ⟨i'.flat, ni'⟩ tr))))))))))⟩

def improvedExpr (xs : List Expr) (finder : Dg) : Expr :=
  .app (.app K.and.term (xs.foldl Expr.app K.pareto.term))
    (.app (.app K.eqBits.term (finderExpr finder)) (finderExpr finder))

theorem Goal.named {k args} (g : Goal H Q k args goal) {xs : List Expr} (names : Names H Q args xs) :
    Named H Q goal (xs.foldl Expr.app k.term) := by
  obtain ⟨_, head, apps⟩ := g
  exact apps.meaning names ⟨k.flat, head⟩

theorem Pareto.meaning {args xs finder} (g : Pareto H Q mem sp args finder goal)
    (hs : IsComp (comp H) (asked Q) sp) (dictOk : Ast.Dict H Q mem) (names : Names H Q args xs) :
    Nm H Q goal (improvedExpr xs finder) := by
  obtain ⟨_, _, _, gp, f, eq, both⟩ := g
  have name := f.meaning hs dictOk
  have eqName := eq.named (.cons name (.cons name .nil))
  exact both.meaning (.cons (gp.named names) (.cons eqName .nil))

def Needs (mem : Heap) : Prop :=
  (B mem 1).d = 0#64 ∨ (B mem 1).d = 4#64 ∨ (B mem 1).d = 5#64 ∨ (B mem 1).d = 6#64

/-- The words at block 19 point at the admission DAG and the optional
second DAG, and for a deferral at a third. Both use the same opened implementations and identity. -/
def Certificates (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sp : SpongeRel)
    (d : Registration) (er info : Dg) : Prop :=
  let a := B mem 18
  let b := B mem 19
  let kind := (B mem 1).d
  ∃ ports exit perm cur im xs goal,
    Identity H Q mem (B mem 20) (B mem 3) ports exit perm ∧
    (kind ≠ 0#64 → Opened H Q mem a.a cur) ∧ Opened H Q mem a.b im ∧
    Names H Q (ports :: exit :: perm :: im.args) xs ∧
    Nm H Q goal (xs.foldl Expr.app K.admits.term) ∧ Certified H Q mem sp d b.a er info goal ∧
    (kind = 4#64 → ∃ c v r z ys mg, Migration H Q mem a.c c v r z ∧
      Names H Q (c :: v :: r :: z :: changeArgs cur im) ys ∧
      Nm H Q mg (ys.foldl Expr.app K.migrates.term) ∧ Certified H Q mem sp d b.b er info mg) ∧
    ((kind = 5#64 ∨ kind = 6#64) →
      let h := recAt mem a.c
      let t := recAt mem (a.c + 2#64)
      ∃ x y z u v w ys pg,
        Ast.Checked H Q mem h.a x ∧ Ast.Checked H Q mem h.b y ∧ Ast.Checked H Q mem h.c z ∧
        Ast.Checked H Q mem h.d u ∧ Ast.Checked H Q mem t.a v ∧ Ast.Checked H Q mem t.b w ∧
        Names H Q (paretoArgs ports cur im [x,y,z,u,v,w]) ys ∧
        Nm H Q pg (improvedExpr ys (B mem 12)) ∧ Certified H Q mem sp d b.b er info pg) ∧
    (kind = 6#64 → ∃ c v r z ys mg, Migration H Q mem a.d c v r z ∧
      Names H Q (c :: v :: r :: z :: changeArgs cur im) ys ∧
      Nm H Q mg (ys.foldl Expr.app K.migrates.term) ∧ Certified H Q mem sp d b.c er info mg)

private theorem checkedName {p : Word} {x : Dg} (h : Ast.Checked H Q mem p x) :
    ∃ e, Named H Q x e := by
  obtain ⟨_, s, name⟩ := h
  exact ⟨_, s.flat, name⟩

theorem Calls.certificates (calls : Calls H Q mem sp)
    (hs : IsComp (comp H) (asked Q) sp) (real : ∀ io, sp io → realSponge 12 0x1f io)
    (dictOk : Ast.Dict H Q mem) (d : Registration) (pin : B mem 7 = d.name) (kind : Needs mem) :
    Certificates H Q mem sp d (B mem 5) (B mem 6) := by
  obtain ⟨ports, exit, perm, cur, identity, old, init, rep, imp, dfr⟩ := calls
  have who := identity kind
  have admission {im : ImplArgs}
      (h : Admission H Q mem sp (B mem 5) (B mem 6) (B mem 7) (B mem 18) (B mem 19) ports exit perm im) :
      ∃ xs goal, Names H Q (ports :: exit :: perm :: im.args) xs ∧
        Nm H Q goal (xs.foldl Expr.app K.admits.term) ∧
        Certified H Q mem sp d (B mem 19).a (B mem 5) (B mem 6) goal := by
    obtain ⟨read, _, g, req⟩ := h
    obtain ⟨_, xs, val⟩ := admission_names who read g
    exact ⟨_, _, xs, val, req.certified hs real d pin⟩
  rcases kind with k | k | k | k
  · obtain ⟨_, h⟩ := init k
    obtain ⟨_, _, names, val, cert⟩ := admission h
    exact ⟨_, _, _, _, _, _, _, who, old, h.1, names, val, cert,
      fun eq => absurd (k.symm.trans eq) (by decide), fun eq => by rcases eq with eq | eq <;> exact absurd (k.symm.trans eq) (by decide),
      fun eq => absurd (k.symm.trans eq) (by decide)⟩
  · obtain ⟨_, _, _, _, _, _, h, mig, g, req⟩ := rep k
    obtain ⟨_, _, names, val, cert⟩ := admission h
    obtain ⟨_, args⟩ := migration_names (old (by rw [k]; decide)) h.1 mig
    exact ⟨_, _, _, _, _, _, _, who, old, h.1, names, val, cert,
      fun _ => ⟨_, _, _, _, _, _, mig, args, g.meaning args, req.certified hs real d pin⟩,
      fun eq => by rcases eq with eq | eq <;> exact absurd (k.symm.trans eq) (by decide),
      fun eq => absurd (k.symm.trans eq) (by decide)⟩
  · obtain ⟨_, _, _, _, _, _, _, _, h, a, b, c, z, p, q, g, req⟩ := imp k
    obtain ⟨_, _, names, val, cert⟩ := admission h
    obtain ⟨_, na⟩ := checkedName a
    obtain ⟨_, nb⟩ := checkedName b
    obtain ⟨_, nc⟩ := checkedName c
    obtain ⟨_, nz⟩ := checkedName z
    obtain ⟨_, np⟩ := checkedName p
    obtain ⟨_, nq⟩ := checkedName q
    obtain ⟨_, args⟩ := pareto_names who (old (by rw [k]; decide)) h.1
      (.cons na (.cons nb (.cons nc (.cons nz (.cons np (.cons nq .nil))))))
    exact ⟨_, _, _, _, _, _, _, who, old, h.1, names, val, cert,
      fun eq => absurd (k.symm.trans eq) (by decide),
      fun _ => ⟨_, _, _, _, _, _, _, _, a, b, c, z, p, q, args, g.meaning hs dictOk args,
        req.certified hs real d pin⟩, fun eq => absurd (k.symm.trans eq) (by decide)⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, a, b, c, z, p, q, g, req, mig, gm, reqm⟩ := dfr k
    obtain ⟨_, _, names, val, cert⟩ := admission h
    obtain ⟨_, na⟩ := checkedName a
    obtain ⟨_, nb⟩ := checkedName b
    obtain ⟨_, nc⟩ := checkedName c
    obtain ⟨_, nz⟩ := checkedName z
    obtain ⟨_, np⟩ := checkedName p
    obtain ⟨_, nq⟩ := checkedName q
    have was := old (by rw [k]; decide)
    obtain ⟨_, args⟩ := pareto_names who was h.1
      (.cons na (.cons nb (.cons nc (.cons nz (.cons np (.cons nq .nil))))))
    obtain ⟨_, margs⟩ := migration_names was h.1 mig
    exact ⟨_, _, _, _, _, _, _, who, old, h.1, names, val, cert,
      fun eq => absurd (k.symm.trans eq) (by decide),
      fun _ => ⟨_, _, _, _, _, _, _, _, a, b, c, z, p, q, args, g.meaning hs dictOk args,
        req.certified hs real d pin⟩,
      fun _ => ⟨_, _, _, _, _, _, mig, margs, gm.meaning margs, reqm.certified hs real d pin⟩⟩

theorem entry_registered {r : SRec} (hs : IsComp (comp H) (asked Q) sp)
    (real : ∀ io, sp io → realSponge 12 0x1f io)
    (run : BookSem agileBook mem sp r) (reg : r.region = 19#64) (ok : r.status = 0#64)
    (d : Registration) (pin : B mem 7 = d.name) (kind : Needs mem) :
    Certificates H Q mem sp d (B mem 5) (B mem 6) := by
  obtain ⟨took, calls⟩ := entry_calls hs run reg ok
  obtain ⟨_, _, dictRun⟩ := took.dictionary
  have dictOk : Ast.Dict H Q mem :=
    dictRun.apply (P := fun _ => Ast.Dict H Q mem) fun _ _ =>
      (Ast.dictM_bwp hs).weaken fun _ _ _ _ post => post.2.2
  exact calls.certificates hs real dictOk d pin kind

open AgileWrap (hashBlock queried trace_comp)

def expectedTerms (d : Registration) (id cfg er info : Dg) : List Dg := [id, cfg, er, info, d.name]

/-- Consume the two witnesses produced together by AgileWrap.checked_move.
Only the actual move's queries are charged to its trace. A different five-block
opening of the public commitment is retained explicitly. -/
theorem checked_certificates {t : Trace} {st inner : Nat → Word} {args cfg : Dg}
    (e : AgileWrap.Evidence st args t)
    (realized : Realized agileBook entryId inner (heapOf t.arena) (record t))
    (d : Registration) (pin : args = chain (comp hashBlock) (expectedTerms d id cfg er info))
    (kind : Needs (heapOf t.arena)) :
    let m := heapOf t.arena
    let T := state entryId t
    let want := expectedTerms d id cfg er info
    (termBlocks m ≠ want ∧ chain (comp hashBlock) (termBlocks m) = chain (comp hashBlock) want ∧
      ChainIn (comp hashBlock) (asked (queried T)) Dg.zero (termBlocks m)) ∨
    (termBlocks m = want ∧ Certificates hashBlock (queried T) m T.spongeRel d er info) := by
  let m := heapOf t.arena
  by_cases same : termBlocks m = expectedTerms d id cfg er info
  · refine .inr ⟨same, ?_⟩
    simp only [termBlocks, expectedTerms, List.cons.injEq, and_true] at same
    obtain ⟨_, _, h5, h6, h7⟩ := same
    rw [← h5, ← h6]
    exact entry_registered (trace_comp e.checked) (hashes_ok e.checked) e.run realized.region realized.ok d h7 kind
  · exact .inl ⟨same, e.commitment.symm.trans pin, e.action.terms.2⟩

/-- Reject an empty packed count, including a nonzero header word with
zero low half. No registration or hash collision assumption is needed. -/
theorem empty_refused {head : Word} (hs : IsComp (comp H) (asked Q) sp)
    (empty : (recAt mem head).b.toNat % 2 ^ 32 = 0) :
    ¬ Request mem sp head er info shape goal := by
  intro h
  have pos := (Invocation.walk h hs).1
  rw [head_size, empty] at pos
  exact Nat.lt_irrefl _ pos

theorem wrong_goal_refused {head : Word} (hs : IsComp (comp H) (asked Q) sp)
    (wrong : goalAt mem (recAt mem head).a (w64 (sizeOfHead mem head - 1)) ≠ goal) :
    ¬ Request mem sp head er info shape goal :=
  fun call => wrong (Invocation.target call hs)

#assert_std_axioms Walk.counts Certified.last admission_names migration_names pareto_names Pareto.meaning Request.certified
  Calls.certificates entry_registered checked_certificates empty_refused wrong_goal_refused

end PanZk.Zkvm.SolanaSquared.Agile.Dag
