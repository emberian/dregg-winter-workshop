-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEvalAux
import PanZk.Zkvm.SolanaSquaredFoldSound
import PanZk.ZkLean.ZkLeanRegionsRoot

/-!
# The sharded certificate call in the Agile book

Region 18 reads a configuration of four pointers. A shard has a transparent
child, an optional region 17 call, and six compressions binding its statement.
The next invocation uses the very same configuration and the count returned
by the port walk. Counts in the two packed arguments are 32-bit fields.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (dg comp asked arg1W_bwp bit_mask mask_not)
open PanZk.Zkvm.SolanaSquared.Fold (childM_bwp fourM_bwp dgS nameWords settledAt)
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.ZkLean.SemVmBook (Hash256 Sponge64 Block64 domZoleanPre domZoleanGoal)
open PanZk.ZkLean.SemVmBookSound (BusAcc zeroAcc goalHashHi zlSettledAcc zlSettledBlocks)

set_option autoImplicit false
set_option maxRecDepth 8192

def words (v : Dg) : Hash256 := (v.a, v.b, v.c, v.d)

structure Config where
  er : Dg
  info : Dg
  shape : Dg
  target : Dg

def config (mem : Heap) (p : Word) : Config :=
  let c := recAt mem p
  ⟨recAt mem c.a, recAt mem c.b, recAt mem c.c, recAt mem c.d⟩

def root (H : Sponge64) (er info goal : Dg) (acc : BusAcc) : Dg :=
  let hi := goalHashHi H (words goal)
  dg (zlSettledAcc H (words er) info.a info.b info.c acc (words goal) hi.1 hi.2 0#64)

def blocks (H : Sponge64) (er info goal : Dg) (acc : BusAcc) : List Block64 :=
  let hi := goalHashHi H (words goal)
  (domZoleanGoal ^^^ 1#64, goal.a, goal.b, goal.c, goal.d, 0#64, 0#64, 0#64) ::
    zlSettledBlocks H (words er) info.a info.b info.c acc (words goal) hi.1 hi.2 0#64

def outPtr (mem : Heap) (base : Word) := base + (mem (base + 4#64)).2

structure ChildRun (mem : Heap) (sp : SpongeRel) (base : Word) (shape settled : Dg) : Prop where
  even : base.getLsbD 0 = false
  low : base.toNat < 2 ^ 32
  call : ∃ f f', BookSem agileBook mem sp ⟨0#64, 0#64, base, f, (mem (base + 4#64)).2, f', 0#64, []⟩
  name : dgS (heapStream mem (outPtr mem base)) 0 = shape
  result : dgS (heapStream mem (outPtr mem base)) (nameWords + settledAt) = settled

/-- The guard sees the entire port count. Only the low half goes into the call. -/
def Ports (mem : Heap) (sp : SpongeRel) (ghPtr expArr expCnt portArr nPorts : Word)
    (acc : BusAcc) (next : Word) : Prop :=
  (nPorts = 0#64 ∧ acc = zeroAcc ∧ next = expCnt) ∨
  (nPorts ≠ 0#64 ∧ ∃ z info st out f f',
    recAt mem z = Dg.zero ∧ recAt mem info = ⟨ghPtr, expArr, expCnt, 0#64⟩ ∧
    recAt mem st = ⟨portArr, z, z, info⟩ ∧
    BookSem agileBook mem sp ⟨17#64, nPorts <<< 32, st, f, out, f', 0#64, []⟩ ∧
    acc = (words (recAt mem (recAt mem out).b), (recAt mem (recAt mem out).c).a,
      (recAt mem (recAt mem out).c).b) ∧ next = (recAt mem (recAt mem out).d).c)

def shardPtr (arr i : Word) := arr + (i <<< 2)
def goalAt (mem : Heap) (arr i : Word) := recAt mem (shardPtr arr i + 2#64)

def Shard (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sp : SpongeRel)
    (c : Config) (arr i prior next : Word) (acc : BusAcc) : Prop :=
  let p := shardPtr arr i
  let h := recAt mem p
  let gh := goalAt mem arr i
  Ports mem sp (p + 2#64) c.info.d prior h.b h.c acc next ∧
    ChildRun mem sp h.a c.shape (root H c.er c.info gh acc) ∧
    ∀ x ∈ blocks H c.er c.info gh acc, Q x

def index (ic : Word) := ic &&& 0xFFFFFFFF#64
def count (ic : Word) := ic >>> 32

/-- One successful activation. Arbitrary standalone calls need not have an
in-range index. The invocation from region 19 starts at zero. -/
def Visit (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (sp : SpongeRel) (ic p ret : Word) : Prop :=
  let d := recAt mem p
  let c := config mem d.b
  let i := index ic
  let n := count ic
  ret = 0#64 ∧ 0 < n.toNat ∧ ∃ next acc, Shard H Q mem sp c d.a i d.c next acc ∧
    (if (i + 1#64).toNat < n.toNat then
      ∃ q f r f', recAt mem q = ⟨d.a, d.b, next, 0#64⟩ ∧
        BookSem agileBook mem sp ⟨18#64, (i + 1#64) ||| (n <<< 32), q, f, r, f', 0#64, []⟩
    else goalAt mem d.a i = c.target)

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sp : SpongeRel}
  {V : Nat → Word} {g : W .mask} {b : Bool} {n : Nat} {es : ESt} {K : SRec → Prop}

private theorem alloc4 {a b' c d : W .u64} (ha : a.id < n) (hb : b'.id < n)
    (hc : c.id < n) (hd : d.id < n) :
    SemBWP mem sp K V g b n es (hashAllocW a b' c d)
      (fun o m _ => n ≤ m ∧ o.id < m ∧ (b = true →
        recAt mem (V o.id) = ⟨V a.id, V b'.id, V c.id, V d.id⟩)) :=
  allocD_bwp (x := ⟨a, b', c, d⟩) ⟨ha, hb, hc, hd⟩

private theorem read4 {p : W .hashPtr} (hp : p.id < n) :
    SemBWP mem sp K V g b n es (hashReadW p) (fun o m _ =>
      n ≤ m ∧ o.1.id < m ∧ o.2.1.id < m ∧ o.2.2.1.id < m ∧ o.2.2.2.id < m ∧
      (b = true → (⟨V o.1.id, V o.2.1.id, V o.2.2.1.id, V o.2.2.2.id⟩ : Dg) =
        recAt mem (V p.id))) := by
  refine (bwp_hashReadW hp).weaken ?_
  intro o m _ le ⟨_, a, c, d, e, h, _⟩
  exact ⟨le, a, c, d, e, fun t => Dg.ext (h t).1 (h t).2.1 (h t).2.2.1 (h t).2.2.2⟩

private theorem settled_eq {er info gh lo hi ghi p bp bph bg out : Dg}
    (h₀ : ghi = comp H ⟨domZoleanGoal ^^^ 1#64, gh.a, gh.b, gh.c⟩ ⟨gh.d, 0#64, 0#64, 0#64⟩ ∧
      asked Q ⟨domZoleanGoal ^^^ 1#64, gh.a, gh.b, gh.c⟩ ⟨gh.d, 0#64, 0#64, 0#64⟩)
    (h₁ : p = comp H ⟨domZoleanPre, er.a, er.b, er.c⟩ ⟨er.d, info.a, info.b, info.c⟩ ∧
      asked Q ⟨domZoleanPre, er.a, er.b, er.c⟩ ⟨er.d, info.a, info.b, info.c⟩)
    (h₂ : bp = comp H p lo ∧ asked Q p lo)
    (h₃ : bph = comp H bp ⟨hi.a, hi.b, info.c, 0#64⟩ ∧ asked Q bp ⟨hi.a, hi.b, info.c, 0#64⟩)
    (h₄ : bg = comp H ⟨domZoleanGoal, gh.a, gh.b, gh.c⟩ ⟨gh.d, ghi.a, ghi.b, 0#64⟩ ∧
      asked Q ⟨domZoleanGoal, gh.a, gh.b, gh.c⟩ ⟨gh.d, ghi.a, ghi.b, 0#64⟩)
    (h₅ : out = comp H bph bg ∧ asked Q bph bg) :
    out = root H er info gh (words lo, hi.a, hi.b) ∧
      ∀ x ∈ blocks H er info gh (words lo, hi.a, hi.b), Q x := by
  obtain ⟨rfl, q₀⟩ := h₀
  obtain ⟨rfl, q₁⟩ := h₁
  obtain ⟨rfl, q₂⟩ := h₂
  obtain ⟨rfl, q₃⟩ := h₃
  obtain ⟨rfl, q₄⟩ := h₄
  obtain ⟨rfl, q₅⟩ := h₅
  exact ⟨rfl, List.forall_mem_cons.mpr ⟨q₀, List.forall_mem_cons.mpr ⟨q₁,
    List.forall_mem_cons.mpr ⟨q₂, List.forall_mem_cons.mpr ⟨q₃, List.forall_mem_cons.mpr ⟨q₄,
    List.forall_mem_cons.mpr ⟨q₅, by simp⟩⟩⟩⟩⟩⟩⟩

/-- The actual region 18 record and all pointers allocated by the caller.
The export array comes from the supplied head, independently of the three
environment metadata words. -/
def Invocation (mem : Heap) (sp : SpongeRel) (head : Word) (er shape goal : Dg)
    (e4 e5 depth : Word) : Prop :=
  let h := recAt mem head
  ∃ p cfg f r f',
    recAt mem p = ⟨h.a, cfg, 0#64, 0#64⟩ ∧
    config mem cfg = ⟨er, ⟨e4, e5, depth, h.c⟩, shape, goal⟩ ∧
    BookSem agileBook mem sp ⟨18#64, h.b <<< 32, p, f, r, f', 0#64, []⟩

set_option maxHeartbeats 1500000 in
theorem runDagM_bwp {z head e4 e5 depth : W .u64} {er shape goal : DW}
    (zero : V z.id = 0#64) (hz : z.id < n) (hp : head.id < n)
    (her : er.Lt n) (hs : shape.Lt n) (hg : goal.Lt n)
    (h4 : e4.id < n) (h5 : e5.id < n) (hd : depth.id < n) :
    SemBWP mem sp (BookSem agileBook mem sp) V g b n es (runDagM z head er shape goal e4 e5 depth)
      (fun _ m _ => n ≤ m ∧ True ∧ (b = true →
        Invocation mem sp (V head.id) (er.v V) (shape.v V) (goal.v V) (V e4.id) (V e5.id) (V depth.id))) := by
  unfold runDagM
  bstep kid hk
  refine SemBWP.step (read4 (by wlt)) ?_
  rintro ⟨arr, cnt, exports, pad⟩ _ _ _ ⟨_, _, _, _, _, hdr⟩
  try dsimp only at *
  bfrag allocD_bwp (by dlt) with ep he
  bfrag alloc4 (by wlt) (by wlt) (by wlt) (by wlt) with mp hm
  bfrag allocD_bwp (by dlt) with shp hsh
  bfrag allocD_bwp (by dlt) with gp hgo
  bfrag alloc4 (by wlt) (by wlt) (by wlt) (by wlt) with cfg hc
  bfrag alloc4 (by wlt) (by wlt) (by wlt) (by wlt) with dag ha
  bstep ic hi
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)) ?_
  intro out _ _ _ ⟨_, _, call, _⟩
  refine .pure fun _ _ _ => ⟨by omega, trivial, fun t => ?_⟩
  have run := call t
  rw [hk, hi] at run
  have h : (⟨V arr.id, V cnt.id, V exports.id, V pad.id⟩ : Dg) = recAt mem (V head.id) := hdr t
  unfold Invocation
  rw [← h]
  refine ⟨V dag.id, V cfg.id, _, _, _, ?_, ?_, run⟩
  · rw [ha t, zero]; rfl
  · simp only [config, hc t, W.fromHashPtr, he t, hm t, hsh t, hgo t]

set_option maxHeartbeats 9000000 in
theorem checkDagProg_bwp (hs : IsComp (comp H) (asked Q) sp) :
    SemBWP mem sp (BookSem agileBook mem sp) V ⟨2⟩ true 3 es checkDagProg
      (fun o _ _ => Visit H Q mem sp (V 0) (V 1) (V o.id)) := by
  unfold checkDagProg
  bstep ic ic0
  bfrag arg1W_bwp (by omega) with dag dag0
  bstep z hz
  bstep one ho
  bstep mask hm
  bstep self hk
  bstep bus hb
  bstep i hi
  bstep cnt hn
  bstep u pos
  refine SemBWP.step (read4 (by wlt)) ?_
  rintro ⟨arr, cfg, prior, pad⟩ _ _ _ ⟨_, _, _, _, _, dr⟩
  try dsimp only at *
  refine SemBWP.step (read4 (by wlt)) ?_
  rintro ⟨ep, mp, shp, tp⟩ _ _ _ ⟨_, _, _, _, _, cr⟩
  try dsimp only at *
  bfrag readD_bwp (by wlt) with er he
  refine SemBWP.step (read4 (by wlt)) ?_
  rintro ⟨e4, e5, depth, exports⟩ _ _ _ ⟨_, _, _, _, _, mr⟩
  try dsimp only at *
  bfrag readD_bwp (by wlt) with shape hsh
  bfrag readD_bwp (by wlt) with target ht
  bstep off hoff
  bstep ptr hptr
  refine SemBWP.step (read4 (by wlt)) ?_
  rintro ⟨base, ports, num, pad'⟩ _ _ _ ⟨_, _, _, _, _, sr⟩
  try dsimp only at *
  bstep gp egp
  bfrag readD_bwp (by wlt) with gh hgh
  bfrag childM_bwp (by wlt) with out child
  bfrag fourM_bwp (by wlt) 0 0 with name en
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, eqName⟩
  bfrag fourM_bwp (by wlt) nameWords settledAt with got egot
  bfrag allocD_bwp (by dlt) with za ez
  bfrag alloc4 (by wlt) (by wlt) (by wlt) (by wlt) with info em
  bfrag alloc4 (by wlt) (by wlt) (by wlt) (by wlt) with init ei
  bstep active act
  bstep bic ebic
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)).weaken ?_
  intro bout _ _ _ ⟨_, _, busRun, _⟩
  bstep fin ef
  refine SemBWP.step (read4 (by wlt)) ?_
  rintro ⟨a₀, lp, hp, fp⟩ _ _ _ ⟨_, _, _, _, _, fr⟩
  try dsimp only at *
  bfrag readD_bwp (by wlt) with lo el
  refine SemBWP.step (read4 (by wlt)) ?_
  rintro ⟨a4, a5, a₆, a₇⟩ _ _ _ ⟨_, _, _, _, _, hr⟩
  try dsimp only at *
  refine SemBWP.step (read4 (by wlt)) ?_
  rintro ⟨f₀, f₁, next, f₃⟩ _ _ _ ⟨_, _, _, _, _, nr⟩
  try dsimp only at *
  lts
  bstep dg1 g1
  bfrag hashD_bwp hs (by dlt) (by dlt) with ghi q0
  bstep dp pre
  bfrag hashD_bwp hs (by dlt) (by dlt) with preH q1
  bfrag hashD_bwp hs (by dlt) (by dlt) with bp q2
  bfrag hashD_bwp hs (by dlt) (by dlt) with bph q3
  bstep dGoal g0
  lts
  bfrag hashD_bwp hs (by dlt) (by dlt) with bg q4
  bfrag hashD_bwp hs (by dlt) (by dlt) with want q5
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, same⟩
  bstep i' ei'
  bstep more test
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  bfrag alloc4 (by wlt) (by wlt) (by wlt) (by wlt) with nd ed
  bstep high eh
  bstep packed epack
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by simp)).weaken ?_
  intro reply _ _ _ ⟨_, _, tailRun, _⟩
  bstep last neg
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, terminal⟩
  refine .pure fun _ _ _ => ?_
  let m : Dg := ⟨V e4.id, V e5.id, V depth.id, V exports.id⟩
  let highAcc : Dg := ⟨V a4.id, V a5.id, V a₆.id, V a₇.id⟩
  let acc : BusAcc := (words (lo.v V), V a4.id, V a5.id)
  have d : (⟨V arr.id, V cfg.id, V prior.id, V pad.id⟩ : Dg) = recAt mem (V 1) := by
    rw [← dag0]; exact dr rfl
  have c : config mem (V cfg.id) = ⟨er.v V, m, shape.v V, target.v V⟩ := by
    have e : (⟨V ep.id, V mp.id, V shp.id, V tp.id⟩ : Dg) = recAt mem (V cfg.id) := cr rfl
    have a : m = recAt mem (V mp.id) := mr rfl
    rw [config, ← e]
    dsimp only
    rw [a, he, hsh, ht]
  have eIdx : V i.id = index (V 0) := by rw [hi, hm, ic0.2]; rfl
  have eCnt : V cnt.id = count (V 0) := by rw [hn, ic0.2]; rfl
  have addr : V ptr.id = shardPtr (V arr.id) (V i.id) := by rw [hptr, hoff]; rfl
  have s : (⟨V base.id, V ports.id, V num.id, V pad'.id⟩ : Dg) =
      recAt mem (shardPtr (V arr.id) (V i.id)) := by rw [← addr]; exact sr rfl
  have goal : goalAt mem (V arr.id) (V i.id) = gh.v V := by rw [goalAt, ← addr, hgh, egp]
  have portsOk : Ports mem sp (V gp.id) (V exports.id) (V prior.id) (V ports.id) (V num.id) acc (V next.id) := by
    have f : (⟨V a₀.id, V lp.id, V hp.id, V fp.id⟩ : Dg) = recAt mem (V fin.id) := fr rfl
    have h : highAcc = recAt mem (V hp.id) := hr rfl
    have nx : V next.id = (recAt mem (V fp.id)).c := congrArg Dg.c (nr rfl)
    have z : recAt mem (V za.id) = Dg.zero := by rw [ez, dw0 hz]
    have mt : recAt mem (V info.id) = ⟨V gp.id, V exports.id, V prior.id, 0#64⟩ := by rw [em, hz]
    have st : recAt mem (V init.id) = ⟨V ports.id, V za.id, V za.id, V info.id⟩ := ei
    rw [act, bit_mask] at ef
    by_cases none : V num.id = 0#64
    · left
      simp only [none, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at ef
      have eq : V fin.id = V init.id := ef
      rw [eq, st, Dg.mk.injEq] at f
      rw [f.2.2.1, z] at h
      rw [f.2.2.2, mt] at nx
      rw [f.2.1, z] at el
      exact ⟨none, by rw [show acc = (words (lo.v V), highAcc.a, highAcc.b) from rfl, el, h]; rfl, nx⟩
    · have call := busRun (by rw [act, bit_mask]; simp [none])
      rw [hb, ebic] at call
      simp only [none, ne_eq, not_false_eq_true, decide_true, ite_true] at ef
      refine .inr ⟨none, V za.id, V info.id, V init.id, V bout.id, _, _, z, mt, st, call, ?_, ?_⟩
      · rw [← ef, ← f]
        change (words (lo.v V), highAcc.a, highAcc.b) = _
        rw [el, h]
      · rw [← ef, ← f]; exact nx
  simp only [dwv, hz, g1, pre, g0] at q0 q1 q3 q4
  have settled := settled_eq (er := er.v V) (info := m) (gh := gh.v V) (hi := highAcc) q0 q1 q2 q3 q4 q5
  obtain ⟨even, low, called, outEq⟩ := child
  rw [outEq] at en egot
  rw [hz] at pos
  unfold Visit
  rw [← d, ← eIdx, ← eCnt]
  dsimp only
  rw [c]
  refine ⟨hz, pos, V next.id, acc, ?_, ?_⟩
  · dsimp only [Shard]
    rw [← s, goal]
    refine ⟨?_, ⟨even, low, called, en.symm.trans (eqName rfl),
      egot.symm.trans ((same rfl).trans settled.1)⟩, settled.2⟩
    rw [egp, addr] at portsOk
    exact portsOk
  · rw [ho] at ei'
    rw [ei'] at test
    split
    · rename_i more'
      have t : (true && (V more.id).getLsbD 0) = true := by rw [test, bit_mask, decide_eq_true more']; rfl
      have run := tailRun t
      rw [hk, epack, eh, ei'] at run
      refine ⟨V nd.id, _, _, _, ?_, run⟩
      rw [ed t, hz]
    · rename_i done
      exact goal.trans (terminal (by rw [neg, test, mask_not, bit_mask, decide_eq_false done]; rfl))

theorem checkDag_of_run (hs : IsComp (comp H) (asked Q) sp) {r : SRec}
    (run : BookSem agileBook mem sp r) (reg : r.region = 18#64) (ok : r.status = 0#64) :
    Visit H Q mem sp r.arg0 r.arg1 r.ret := by
  refine eval_unpack run ok checkDagId "ssq_agile_dag" 0 checkDagProg reg rfl
    (fun x y _ ret => Visit H Q mem sp x y ret) ?_
  intro x y cs _ V es hx hy _
  rw [← hx, ← hy]
  exact checkDagProg_bwp hs

#assert_std_axioms runDagM_bwp checkDagProg_bwp checkDag_of_run

end PanZk.Zkvm.SolanaSquared.Agile.Dag
