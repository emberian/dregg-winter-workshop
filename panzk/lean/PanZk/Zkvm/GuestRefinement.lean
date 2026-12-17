import PanZk.Zkvm.GuestInduction

/-! Counter refinement at the returned digest and child-descriptor boundaries.
See docs/notes/guest-refinement.md for the extraction obligations. -/
namespace PanZk.Zkvm.GuestRefinement

open GuestInduction FixedPointSemVmVerifier SemBookWP SemVmRefine SemVmRegionsEmit SemReg
open SemDsl DagPcdAndMegacircuit
set_option autoImplicit false
set_option maxHeartbeats 1600000

abbrev Hash := Boundary → Boundary → Boundary

/-- The counter uses a single aligned eight-word input and four-word output. -/
def Aligned (hash : Hash) (packet : List Word) : Prop :=
  ∃ x y, packet = words x ++ words y ++ words (hash x y)

/-- The arena pair for a hash allocation uses XOR, even at odd pointers. -/
def returned (mem : Heap) (ptr : Word) : Boundary :=
  ((mem ptr).1, (mem ptr).2, mem (ptr ^^^ 1#64))

theorem counter_return (hash : Hash) (mem : Heap) (fuel : Word) (rs : List Reply)
    (ok : (evalSrc counterStepSrc 0#64 0#64 fuel [] rs).status = 0#64)
    (log : ∀ qr ∈ (evalSrc counterStepSrc 0#64 0#64 fuel [] rs).log,
      ReplyOk mem (Aligned hash) qr) :
    let x := observed mem
    let y := bump x
    returned mem (evalSrc counterStepSrc 0#64 0#64 fuel [] rs).ret = hash x y ∧ Leaf x y := by
  have ops : counterStepSrc.ops = [.const 1#64, .const 0#64, .consRead 2 3,
      .const 1#64, .add 3 6, .consRead 2 7, .const 1#64, .add 4 10, .isZero 11,
      .trap 12, .hashAl [4,5,8,9,11,5,8,9] 4, .hashAlloc 2 13 14 15 16] := rfl
  have cost : counterStepSrc.cost = 1 := rfl
  have ret : counterStepSrc.ret = 17 := rfl
  have hf : ¬ fuel.toNat < 1 := by
    intro bad
    simp [evalSrc, ops, List.foldl, estepX, estep, einit, cost, bad, ESt.push,
      ESt.pushAll, ESt.runs, ESt.ask, readOp, trapOp, hashAlOp, allocOp] at ok
  obtain ⟨_, u, v, packet⟩ := counter_trace mem _ _ _ _ _ hf ok log
  simp only [words, List.cons_append, List.nil_append, List.cons.injEq] at packet
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,reply⟩ := packet
  have hx : observed mem = u := Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
  have hy : bump (observed mem) = v := Prod.ext e4 (Prod.ext e5 (Prod.ext e6 e7))
  subst u v
  let d := hash (observed mem) (bump (observed mem))
  change rs.tail.tail.headD [] = words d at reply
  have ok' := ok
  simp only [evalSrc, ops, List.foldl_cons, List.foldl_nil, estepX, estep, einit, cost,
    hf, ite_false, ESt.push, ESt.pushAll, ESt.v, ESt.runs, ESt.ask, ESt.reply,
    readOp, trapOp, hashAlOp, allocOp, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.nil_append, List.cons_append, Option.getD_some, Bool.true_and, decide_true, ite_true,
    show (1#64).getLsbD 0 = true by decide, maskOf_getLsbD_zero] at ok'
  split at ok'
  · simp at ok'
  rename_i h
  have use : ¬(rs.headD [])[0]?.getD 0#64 + 1#64 = 0#64 := by simpa using h
  dsimp only
  refine And.intro ?_ ⟨mem,fuel,rs,d,hf,ok,?_⟩ <;>
    simp only [evalSrc, ops, ret, List.foldl_cons, List.foldl_nil, estepX, estep, einit, cost,
      hf, ite_false, ESt.push, ESt.pushAll, ESt.v, ESt.runs, ESt.ask, ESt.reply,
      readOp, trapOp, hashAlOp, allocOp, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.nil_append, List.cons_append, Option.getD_some, Bool.true_and, decide_true, ite_true,
      show (1#64).getLsbD 0 = true by decide, maskOf_getLsbD_zero, use, decide_false,
      Bool.false_eq_true, List.forall_mem_cons, ReplyOk, reply, words, List.range_succ,
      List.range_zero, List.map_cons, List.map_nil] at log ⊢
  · obtain ⟨_,_,_,⟨p,hp,alloc⟩,_⟩ := log
    rw [hp]
    have first : mem p = (d.1, d.2.1) := by simpa using alloc 0 _ rfl
    have last : mem (p ^^^ 1#64) = d.2.2 := alloc 1 _ rfl
    change returned mem p = d
    rw [returned, first, last]
  · obtain ⟨h0,h1,_,ha,_⟩ := log
    exact ⟨h0,h1,⟨rfl, by rw [h0,h1]; rfl⟩,ha,by simp⟩

/-- Unlike the allocator, the descriptor array is addressed by addition. -/
def four (mem : Heap) (p : Word) : Boundary :=
  ((mem p).1, (mem p).2, mem (p + 1#64))

structure Child where
  flag : Word
  steps : Word
  pre : Boundary
  post : Boundary

def child (mem : Heap) (i : Nat) : Child :=
  let p := (mem 4#64).2 + BitVec.ofNat 64 (18 * i)
  ⟨(mem p).1, (mem (p + 17#64)).2, four mem (p + 10#64), four mem (p + 12#64)⟩

def Child.claim (c : Child) : Claim :=
  if c.flag.getLsbD 0 then .seq c.steps.toNat c.pre c.post else .step c.pre c.post

def arity (mem : Heap) := (mem 4#64).1.toNat
def count (mem : Heap) := (mem 19#64).2
def imports (mem : Heap) := (List.range (arity mem)).map fun i => (child mem i).claim
def exportClaim (mem : Heap) := Claim.seq (count mem).toNat (four mem 20#64) (four mem 22#64)

/-- Projection of the transition-mode entry and planner checks needed for
logical composition. In particular the count comparison is still modular. -/
structure Guards (mem : Heap) : Prop where
  sequential : (mem 19#64).1 = 1#64
  mode : (mem 19#64).1.getLsbD 0 = decide (count mem ≠ 0#64)
  width : arity mem = if (count mem).toNat = 1 then 1 else 2
  role : ∀ i < arity mem, (child mem i).flag.getLsbD 0 = decide (i = 0 ∧ 1 < (count mem).toNat)
  predecessor : ∀ i < arity mem, (child mem i).flag.getLsbD 0 = true →
    (child mem i).steps + 1#64 = count mem
  chain : ∀ i, i + 1 < arity mem → (child mem i).post = (child mem (i+1)).pre
  first : four mem 20#64 = (child mem 0).pre
  last : four mem 22#64 = (child mem (arity mem - 1)).post

theorem Guards.nonzero {mem : Heap} (g : Guards mem) : count mem ≠ 0#64 := by
  have mode := g.mode
  rw [g.sequential, bit0_one64] at mode
  exact of_decide_eq_true mode.symm

theorem exact_count {k n : Word} (succ : k + 1#64 = n) (pos : n ≠ 0#64) :
    n.toNat = k.toNat + 1 := by
  have e := congrArg BitVec.toNat succ
  rw [BitVec.toNat_add, BitVec.toNat_one (by decide)] at e
  rw [ne_eq, BitVec.toNat_eq, BitVec.toNat_zero] at pos
  have h := k.isLt
  omega

theorem plan_layer (mem : Heap) (g : Guards mem) (base : List Sequent) :
    Layer base (imports mem) (exportClaim mem) := by
  unfold imports exportClaim
  rw [g.first, g.last]
  by_cases seed : (count mem).toNat = 1
  · have width : arity mem = 1 := by simp [g.width, seed]
    have role := g.role 0 (by omega)
    simp only [seed, Nat.lt_irrefl, and_false, decide_false] at role
    rw [width, seed]
    change Layer base [(child mem 0).claim] (.seq 1 _ (child mem 0).post)
    simp only [Child.claim, role, Bool.false_eq_true, ite_false]
    exact .seed
  · have width : arity mem = 2 := by simp [g.width, seed]
    have more : 1 < (count mem).toNat := by
      have p := g.nonzero
      rw [ne_eq, BitVec.toNat_eq, BitVec.toNat_zero] at p
      omega
    have r := g.role 0 (by omega)
    have s := g.role 1 (by omega)
    simp only [more, and_true, Nat.one_ne_zero, decide_false, decide_true] at r s
    have e := exact_count (g.predecessor 0 (by omega) r) g.nonzero
    rw [width,e]
    change Layer base [(child mem 0).claim,(child mem 1).claim] (.seq _ _ (child mem 1).post)
    simp only [Child.claim, r, s, Bool.false_eq_true, ite_true, ite_false, g.chain 0 (by omega)]
    exact .append

inductive Evidence where
  | run (mem : Heap) (fuel : Word) (rs : List Reply)
  | plan (mem : Heap)

/-- Target for extraction from one verified record, with ordered imports.
The claimed pair is compared only through the returned digest. -/
inductive Extracted (hash : Hash) : Evidence → List Claim → Claim → Prop where
  | run {mem : Heap} {fuel : Word} {rs : List Reply} {x y : Boundary} :
      (evalSrc counterStepSrc 0#64 0#64 fuel [] rs).status = 0#64 →
      (∀ qr ∈ (evalSrc counterStepSrc 0#64 0#64 fuel [] rs).log,
        ReplyOk mem (Aligned hash) qr) →
      returned mem (evalSrc counterStepSrc 0#64 0#64 fuel [] rs).ret = hash x y →
      Extracted hash (.run mem fuel rs) [] (.step x y)
  | plan {mem : Heap} : Guards mem →
      Extracted hash (.plan mem) (imports mem) (exportClaim mem)

/-- A collision between the input queried by this run and the opened claim. -/
def Clash (hash : Hash) : Evidence → Claim → Prop
  | .run mem _ _, .step x y =>
    let a := observed mem
    (a, bump a) ≠ (x, y) ∧ hash a (bump a) = hash x y
  | _, _ => False

theorem refine_or_clash {hash : Hash} {e : Evidence} {xs : List Claim} {out : Claim}
    (base : List Sequent) (ex : Extracted hash e xs out) :
    Layer base xs out ∨ Clash hash e out := by
  cases ex with
  | plan guards => exact .inl (plan_layer _ guards base)
  | @run mem fuel rs x y ok log pin =>
    obtain ⟨ret, leaf⟩ := counter_return hash mem fuel rs ok log
    by_cases eq : (observed mem, bump (observed mem)) = (x, y)
    · cases eq
      exact .inl (.step leaf)
    · exact .inr ⟨eq,ret.symm.trans pin⟩

/-- Restrict the induction checker to invocations in this cone. This lets us
charge an actual collision without assuming a globally injective hash.
`extract`, that each checked vertex's witness decodes to an `Extracted`
record (including `Guards` for plan vertices), is a hypothesis here. -/
theorem counter_sound {V W Salt Digest : Type} (g : Log V W Salt Digest)
    (root : V) (ok : g.accepted root) (hash : Hash) (decode : W → Evidence)
    (extract : ∀ v, InCausalCone g.parents v root → g.Checked v →
      Extracted hash (decode (g.record v).localWit)
        ((g.record v).imports.map BusOpening.payload) (g.output v)) :
    (∃ v, InCausalCone g.parents v root ∧ g.Failure v) ∨
    Nonempty (LogBusCollision g.commit g.openings) ∨
    (∃ v, InCausalCone g.parents v root ∧ g.Checked v ∧
      Clash hash (decode (g.record v).localWit) (g.output v)) ∨
    ∀ v, InCausalCone g.parents v root → Valid [] (g.output v) := by
  classical
  by_cases bad : ∃ v, InCausalCone g.parents v root ∧ g.Checked v ∧
      Clash hash (decode (g.record v).localWit) (g.output v)
  · exact .inr (.inr (.inl bad))
  let seen := fun (xs : List Claim) (w : W) (out : Claim) =>
    ∃ v, InCausalCone g.parents v root ∧ g.Checked v ∧
      xs = (g.record v).imports.map BusOpening.payload ∧
      w = (g.record v).localWit ∧ out = g.output v
  let restricted : Log V W Salt Digest := { g with check := fun xs w out => decide (seen xs w out) }
  have refines : ∀ xs w out, restricted.check xs w out = true → Layer [] xs out := by
    intro xs w out h
    obtain ⟨v,path,checked,rfl,rfl,rfl⟩ := of_decide_eq_true (show decide (seen xs w out) = true from h)
    exact (refine_or_clash [] (extract v path checked)).resolve_right fun c => bad ⟨v,path,checked,c⟩
  rcases restricted.sound [] refines root ok with ⟨v,path,pass,fail⟩ | bus | valid
  · left
    refine ⟨v,path,pass,?_⟩
    rintro ⟨checked,parents⟩
    have ⟨a,b,c,d,_⟩ := checked
    exact fail ⟨⟨a,b,c,d,decide_eq_true (show seen _ _ _ from ⟨v,path,checked,rfl,rfl,rfl⟩)⟩,parents⟩
  · exact .inr (.inl bus)
  · exact .inr (.inr (.inr valid))

#assert_std_axioms counter_return exact_count plan_layer refine_or_clash counter_sound
end PanZk.Zkvm.GuestRefinement
