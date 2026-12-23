import PanZk.Zkvm.SemBookWP
import PanZk.Zkvm.SemBookRow0
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.SemBookFacts`: a book's anchor gate from its regions' operations

`checkBookAnchors` (`SemBookWP`) reads three things of each region off its compiled effects
(`chainedRegions`, `peeksChains`): the sources of its reads by position, whether it reads another
region by shift, and how many adjacent calls it makes. Deciding them in the kernel compiles every
region of the book, which a large book cannot afford (the response book's `peeksChains` alone took
12.6 GB). The compiler emits exactly one effect per call, static read and read by position, in
program order, with the source, row and keying of the operation (`compile_anchorEff`), so all
three are functions of the operation list.

`RegionFacts` collects what the gate reads of one region: its id and cost, those three, and the
static scan's row-0 targets, constant callees, field-free flag and pointer-link callees
(`linkKeys`; the scan's `lookupSafe` against any set of chained regions is a function of them,
`scanRegionOps_lookupSafe`). `checkFacts` is the gate over a list of facts, and
`checkBookAnchors_eq_facts` says the gate of a book is `checkFacts` of its regions' facts. A book
whose regions are concatenated lists has facts that are the concatenated lists of facts, so the
gate of a composed book is decided from its parts' facts without compiling anything.

The executor also refuses a second row-0 call to a region in one run (`SemBookRow0.row0Once`,
read off `callScan`); the facts carry that scan too, and `anchors_of_facts` gives both
`checkBookAnchors` and `row0Once` of a book from one decision over its facts (`acceptsFacts`), so
the books the Lean check accepts are the books the executor runs.
-/

namespace PanZk.Zkvm.SemBookFacts

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP

set_option autoImplicit false

/-! ## 1. The compiled effects the gate reads, from the operations -/

/-- What the gate reads of an effect: a static read's source, row and keying, a call's adjacency. -/
inductive AnchorEff where
  | look (src : Nat) (pos : StaticAt) (keyed : Bool)
  | call (adj : Bool)
  deriving DecidableEq, Repr

def _root_.PanZk.Zkvm.SemVmRegionsEmit.Effect.anchorEff : Effect → Option AnchorEff
  | .look p => some (.look p.src p.pos p.keyed)
  | .call p => some (.call p.adj)
  | _ => none

/-- The effect an operation compiles to, as far as the gate reads it. -/
def _root_.PanZk.Zkvm.SemVmRegionsEmit.SOp.anchorEff : SOp → Option AnchorEff
  | .look _ src pos _ _ _ => some (.look src pos true)
  | .peek _ src pos _ => some (.look src pos false)
  | .call _ _ _ _ _ adj => some (.call adj)
  | .callRow0 .. => some (.call false)
  | _ => none

private theorem materialize_effects (l : WordLin) (st : RSt) :
    (materialize l st).2.effects = st.effects := by
  unfold materialize
  split
  · rfl
  · split <;> rfl

private theorem asMask_effects (c : WordLin) (st : RSt) :
    (asMask c st).2.effects = st.effects := by
  unfold asMask
  split
  · rfl
  · split
    · rfl
    · exact materialize_effects c st

private theorem asId_effects (l : WordLin) (st : RSt) :
    (asId l st).2.effects = st.effects := by
  unfold asId
  split
  · rfl
  · exact materialize_effects l st

private theorem matList_effects : ∀ (ls : List WordLin) (st : RSt),
    (matList ls st).2.effects = st.effects
  | [], _ => rfl
  | l :: ls, st => (matList_effects ls _).trans (materialize_effects l st)

private theorem enable_effects (c : WordLin) (st : RSt) :
    (enable c st).2.effects = st.effects := by
  unfold enable
  have h1 := asMask_effects c st
  generalize asMask c st = r1 at h1 ⊢
  obtain ⟨m, s1⟩ := r1
  dsimp only at h1 ⊢
  split
  · exact (materialize_effects _ _).trans h1
  · split <;> exact h1

private theorem stepOp_anchorEff (st : RSt) (op : SOp) :
    (stepOp st op).effects.filterMap Effect.anchorEff =
      op.anchorEff.toList ++ st.effects.filterMap Effect.anchorEff := by
  cases op
  case const | xor | not | or | ltu | isZero | neZero | extLin | extMul | extFromWords | extToWords =>
    rfl
  case and a b =>
    dsimp only [stepOp, opAnd]
    split <;> rfl
  case trap c =>
    simp [stepOp, opTrap, trapState, asMask_effects, materialize_effects, SOp.anchorEff]
  case shift a sh =>
    dsimp only [stepOp, opShift]
    cases bareWord? (val st a) with
    | some _ => rfl
    | none => simp [pushVal, materialize_effects, SOp.anchorEff]
  case add a b =>
    simp [stepOp, opAdd, pushVal, asId_effects, SOp.anchorEff]
  case sub a b =>
    simp [stepOp, opAdd, pushVal, asId_effects, SOp.anchorEff]
  case mul a b =>
    simp [stepOp, opMul, pushVal, List.filterMap, Effect.anchorEff, materialize_effects, SOp.anchorEff]
  case bit0 a =>
    simp [stepOp, opBit0, pushVal, asMask_effects, SOp.anchorEff]
  case mux m t f =>
    simp [stepOp, opMux, pushVal, asMask_effects, SOp.anchorEff]
  case consRead c p =>
    simp [stepOp, opRead, pushVal, List.filterMap, Effect.anchorEff, materialize_effects, enable_effects,
      SOp.anchorEff]
  case consAlloc c f s =>
    simp [stepOp, opAlloc, pushVal, List.filterMap, Effect.anchorEff, materialize_effects, enable_effects,
      SOp.anchorEff]
  case hashRead c p =>
    simp [stepOp, opHashRead, pushVal, List.filterMap, Effect.anchorEff, materialize_effects, enable_effects,
      SOp.anchorEff]
  case hashAlloc c v0 v1 v2 v3 =>
    simp [stepOp, opHashAlloc, pushVal, List.filterMap, Effect.anchorEff, matList_effects, enable_effects,
      SOp.anchorEff]
  case hash c ins =>
    simp [stepOp, opHash, pushVal, List.filterMap, Effect.anchorEff, matList_effects, enable_effects,
      SOp.anchorEff]
  case call c k a0 a1 cs adj =>
    simp [stepOp, opCall, pushVal, callState, Effect.anchorEff, materialize_effects,
      matList_effects, enable_effects, SOp.anchorEff]
  case callRow0 c src a0 a1 cs =>
    simp [stepOp, opCall, pushVal, callState, Effect.anchorEff, materialize_effects,
      matList_effects, enable_effects, SOp.anchorEff]
  case hashAl ins nout =>
    simp [stepOp, opHashAl, List.filterMap, Effect.anchorEff, matList_effects, SOp.anchorEff]
  case look c src pos a0 a1 cs =>
    simp [stepOp, opLook, pushVals, Effect.anchorEff, materialize_effects, matList_effects,
      enable_effects, SOp.anchorEff]
  case peek c src pos n =>
    simp [stepOp, opPeek, pushVals, Effect.anchorEff, materialize_effects, enable_effects,
      SOp.anchorEff]
  case tread c key tbl pos n =>
    simp [stepOp, opTread, pushVals, List.filterMap, Effect.anchorEff, materialize_effects, enable_effects,
      SOp.anchorEff]
  case block c ins =>
    simp [stepOp, opBlock, List.filterMap, Effect.anchorEff, matList_effects, SOp.anchorEff]
  case twistRd p cell c a =>
    simp [stepOp, opTwistRd, pushVal, List.filterMap, Effect.anchorEff, materialize_effects, enable_effects,
      SOp.anchorEff]
  case twistWr cell v =>
    simp [stepOp, opTwistWr, List.filterMap, Effect.anchorEff, materialize_effects, SOp.anchorEff]
  case reserve n =>
    simp [stepOp, SOp.anchorEff]

private theorem stepX_anchorEff (sb : Nat) (p : RSt × XSt) (op : SOp) :
    (stepX sb p op).1.effects.filterMap Effect.anchorEff =
      op.anchorEff.toList ++ p.1.effects.filterMap Effect.anchorEff := by
  cases op with
  | extLin _ _ => rfl
  | extMul _ _ => simp [stepX, fieldRow, List.filterMap, Effect.anchorEff, SOp.anchorEff]
  | extFromWords _ => rfl
  | extToWords a =>
    dsimp only [stepX]
    cases ELin.bareSlot? (xval p.2 a) with
    | some s => rfl
    | none => simp [fieldRow, List.filterMap, Effect.anchorEff, SOp.anchorEff]
  | _ => exact stepOp_anchorEff p.1 _

private theorem foldl_stepX_anchorEff (sb : Nat) :
    ∀ (ops : List SOp) (p : RSt × XSt),
      (ops.foldl (stepX sb) p).1.effects.filterMap Effect.anchorEff =
        (ops.filterMap SOp.anchorEff).reverse ++ p.1.effects.filterMap Effect.anchorEff
  | [], _ => rfl
  | op :: ops, p => by
    rw [List.foldl_cons, foldl_stepX_anchorEff sb ops _, stepX_anchorEff sb p op, List.filterMap_cons]
    cases op.anchorEff <;> simp

/-- **The compiled effects the gate reads are the operations'**, one for each call, static read
and read by position, in program order. -/
theorem compile_anchorEff (src : SemSrc) :
    (compile src).effects.filterMap Effect.anchorEff = src.ops.filterMap SOp.anchorEff := by
  have h1 : (compile src).effects = (materialize (runOps src).status (runOps src)).2.effects.reverse := rfl
  rw [h1, List.filterMap_reverse, materialize_effects]
  unfold runOps run2
  rw [foldl_stepX_anchorEff src.slotBase src.ops _]
  simp [initSt]

/-! ## 2. Peeked sources, shift readers and adjacent ports from the operations -/

/-- The source of a read by position. -/
def peekOf : AnchorEff → Option Nat
  | .look src _ false => some src
  | _ => none

/-- A read by shift of another region than `rid`, not keyed. -/
def crossOf (rid : Nat) : AnchorEff → Bool
  | .look src (.shift _) false => src != rid
  | _ => false

private theorem peeks_effects : ∀ (l : List Effect),
    (l.filterMap Effect.asLook).filterMap (fun lp => if lp.keyed then none else some lp.src) =
      (l.filterMap Effect.anchorEff).filterMap peekOf
  | [] => rfl
  | e :: l => by
    have ih := peeks_effects l
    cases e with
    | look p =>
      cases hk : p.keyed <;>
        simp [List.filterMap_cons, Effect.asLook, Effect.anchorEff, peekOf, hk, ih]
    | call p => simp [List.filterMap_cons, Effect.asLook, Effect.anchorEff, peekOf, ih]
    | _ => simp [List.filterMap_cons, Effect.asLook, Effect.anchorEff, ih]

/-- A test of static reads that reads only their source, row and keying, on effects. -/
private theorem any_look_effects (p : LookPort → Bool) (q : AnchorEff → Bool)
    (hp : ∀ lp : LookPort, p lp = q (.look lp.src lp.pos lp.keyed)) (hq : ∀ a, q (.call a) = false) :
    ∀ (l : List Effect), (l.filterMap Effect.asLook).any p = (l.filterMap Effect.anchorEff).any q
  | [] => rfl
  | e :: l => by
    have ih := any_look_effects p q hp hq l
    cases e with
    | look lp => simp [Effect.asLook, Effect.anchorEff, hp, ih]
    | call cp => simp [List.filterMap_cons, Effect.asLook, Effect.anchorEff, hq, ih]
    | _ => simp [List.filterMap_cons, Effect.asLook, Effect.anchorEff, ih]

private theorem adjPorts_effects : ∀ (l : List Effect),
    (l.flatMap Effect.adjPorts).length = (l.filterMap Effect.anchorEff).countP (· == .call true)
  | [] => rfl
  | e :: l => by
    have ih := adjPorts_effects l
    cases e with
    | call p =>
      cases ha : p.adj <;>
        simp [List.flatMap_cons, Effect.adjPorts, Effect.anchorEff, ha, ih, Nat.add_comm]
    | _ => simp [List.flatMap_cons, List.filterMap_cons, Effect.adjPorts, Effect.anchorEff, ih]

/-! ## 3. The pointer-link scan against any chained set, from one scan -/

/-- Whether a pointer link to the callee `k` (`none`: not a static constant) may land in a
region of `forbidden`. -/
def linkOk (forbidden : List Nat) : Option Nat → Bool
  | some kv => !forbidden.contains kv
  | none => forbidden.isEmpty

/-- The callee of an operation's pointer link (a non-adjacent `call`), as the scan reads it. -/
def linkHere (st : StaticOpScan) : SOp → List (Option Nat)
  | .call _ k _ _ _ false => [lookupConstNat st.constWires k]
  | _ => []

/-- The scan state with its verdict forgotten. -/
def normScan (st : StaticOpScan) : StaticOpScan := { st with lookupSafe := true }

/-- The pointer-link callees of `ops`, in order, read along the scan from `st`. -/
def linkKeysGo : StaticOpScan → List SOp → List (Option Nat)
  | _, [] => []
  | st, op :: ops => linkHere st op ++ linkKeysGo (normScan (stepStaticOpScan [] st op)) ops

private theorem step_norm (F : List Nat) (st : StaticOpScan) (op : SOp) :
    normScan (stepStaticOpScan F st op) = normScan (stepStaticOpScan [] (normScan st) op) := by
  unfold stepStaticOpScan normScan
  cases hf : op.noField
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases op <;> try rfl
    case call c k a0 a1 cs adj =>
      cases adj
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases lookupConstNat st.constWires k <;> rfl
      · rfl

private theorem step_lookupSafe (F : List Nat) (st : StaticOpScan) (op : SOp) :
    (stepStaticOpScan F st op).lookupSafe =
      (st.lookupSafe && op.noField && (linkHere st op).all (linkOk F)) := by
  unfold stepStaticOpScan
  cases hf : op.noField
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
    cases op <;> try simp [linkHere]
    case call c k a0 a1 cs adj =>
      cases adj
      · simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true]
        cases lookupConstNat st.constWires k <;> simp [linkOk]
      · simp

private theorem linkHere_norm (st : StaticOpScan) (op : SOp) : linkHere (normScan st) op = linkHere st op := by
  cases op <;> rfl

private theorem foldl_lookupSafe (F : List Nat) : ∀ (ops : List SOp) (st : StaticOpScan),
    (ops.foldl (stepStaticOpScan F) st).lookupSafe =
      (st.lookupSafe && ops.all SOp.noField && (linkKeysGo (normScan st) ops).all (linkOk F))
  | [], st => by simp [linkKeysGo]
  | op :: ops, st => by
    rw [List.foldl_cons, foldl_lookupSafe F ops, step_norm, step_lookupSafe]
    simp only [linkKeysGo, linkHere_norm, List.all_cons, List.all_append]
    cases st.lookupSafe <;> cases op.noField <;> cases (linkHere st op).all (linkOk F) <;> simp

/-- The pointer-link callees of a region's operations, in order. -/
def linkKeys (src : SemSrc) : List (Option Nat) :=
  let st0 : StaticOpScan :=
    { n := 2 + src.ncarry, trueWires := [], constWires := [], row0Targets := [], constCalls := [],
      lookupSafe := true }
  linkKeysGo st0 src.ops

/-- **The pointer-link scan against any set of chained regions**: the operations are field-free
and each pointer link's callee is a static constant outside the set (any callee, when the set is
empty). -/
theorem scanRegionOps_lookupSafe (forbidden : List Nat) (src : SemSrc) :
    (scanRegionOps forbidden src).lookupSafe =
      (src.ops.all SOp.noField && (linkKeys src).all (linkOk forbidden)) := by
  unfold scanRegionOps linkKeys
  rw [foldl_lookupSafe]
  rfl

/-! ## 4. A region's facts and the gate over them -/

/-- What `checkBookAnchors` reads of one region. -/
structure RegionFacts where
  id : Nat
  cost : Nat
  /-- Sources of its reads by position, with repeats. -/
  peeks : List Nat
  /-- It reads another region by shift, not keyed. -/
  crossShift : Bool
  /-- Its adjacent calls. -/
  adjCount : Nat
  /-- `uncondRow0Targets`. -/
  row0 : List Nat
  /-- `uncondConstCalls`. -/
  constCalls : List Nat
  /-- Every operation is field-free. -/
  noField : Bool
  /-- `linkKeys`. -/
  links : List (Option Nat)
  /-- `callScan`'s row-0 targets, static callees, adjacent call and dynamic callee. -/
  r0calls : List Nat
  callees : List Nat
  selfCall : Bool
  dynamic : Bool
  deriving DecidableEq, Repr

/-- A region's facts, read off its operations (no compilation). -/
def factsOf (src : SemSrc) : RegionFacts :=
  let effs := src.ops.filterMap SOp.anchorEff
  let sc := scanRegionOps [] src
  { id := src.regionId, cost := src.cost,
    peeks := effs.filterMap peekOf,
    crossShift := effs.any (crossOf src.regionId),
    adjCount := effs.countP (· == .call true),
    row0 := sc.row0Targets, constCalls := sc.constCalls,
    noField := src.ops.all SOp.noField,
    links := linkKeys src,
    r0calls := (callScan src).row0, callees := (callScan src).callees,
    selfCall := (callScan src).self, dynamic := (callScan src).dynamic }

/-- `chainedRegions` over facts. -/
def chainedF (fs : List RegionFacts) : List Nat :=
  fs.flatMap (·.peeks) ++ fs.filterMap fun f => if f.crossShift then some f.id else none

/-- `activeExecRegions` over facts. -/
def activeF (fs : List RegionFacts) (entryId : Nat) : List Nat :=
  if !(fs.any fun f => f.id == entryId) then
    []
  else
    (List.range fs.length).foldl
      (fun acc _ =>
        let nexts := fs.flatMap fun f => if acc.contains f.id then f.row0 ++ f.constCalls else []
        (acc ++ nexts).eraseDups)
      [entryId]

/-- `activelyRow0Anchored` over facts. -/
def anchoredF (fs : List RegionFacts) (entryId target : Nat) : Bool :=
  let active := activeF fs entryId
  (target == entryId && fs.any (fun f => f.id == entryId)) ||
  fs.any fun f => active.contains f.id && f.row0.contains target

/-- **`checkBookAnchors` over a list of region facts.** -/
def checkFacts (fs : List RegionFacts) (entryId : Nat) : Bool :=
  let chained := chainedF fs
  (fs.all fun f => decide (1 ≤ f.cost ∧ f.cost < 2 ^ 64)) &&
  ((fs.all fun f => decide (f.id < 2 ^ 64)) && nodupNat (fs.map (·.id))) &&
  (chained.all fun r => fs.any fun f => f.id == r && f.adjCount == 1) &&
  (fs.any fun f => f.id == entryId) &&
  chained.all (anchoredF fs entryId) &&
  fs.all (fun f => f.noField && f.links.all (linkOk chained))

theorem chainedRegions_eq (b : SemBook) : chainedRegions b = chainedF (b.srcs.map factsOf) := by
  unfold chainedRegions peeked shiftReaders chainedF
  simp only [List.flatMap_map, List.filterMap_map, Function.comp_def]
  congr 1
  · congr 1; funext s
    rw [peeks_effects, compile_anchorEff]; rfl
  · congr 1; funext s
    rw [any_look_effects _ (crossOf s.regionId)
      (fun lp => by obtain ⟨_, _, _, _, pos, keyed⟩ := lp; cases keyed <;> cases pos <;> simp [crossOf])
      (fun _ => rfl), compile_anchorEff]
    rfl

theorem activeExecRegions_eq (b : SemBook) (entryId : Nat) :
    activeExecRegions b entryId = activeF (b.srcs.map factsOf) entryId := by
  unfold activeExecRegions activeF
  simp only [List.any_map, List.length_map, List.flatMap_map, Function.comp_def]
  rfl

theorem activelyRow0Anchored_eq (b : SemBook) (entryId target : Nat) :
    activelyRow0Anchored b entryId target = anchoredF (b.srcs.map factsOf) entryId target := by
  unfold activelyRow0Anchored anchoredF
  rw [← activeExecRegions_eq]
  simp only [List.any_map, Function.comp_def]
  rfl

/-- **The anchor gate of a book is the gate over its regions' facts.** -/
theorem checkBookAnchors_eq_facts (b : SemBook) (entryId : Nat) :
    checkBookAnchors b entryId = checkFacts (b.srcs.map factsOf) entryId := by
  unfold checkBookAnchors checkFacts checkBookCosts checkUniqueRegionIds peeksChains
  have hch := chainedRegions_eq b
  have han : activelyRow0Anchored b entryId = anchoredF (b.srcs.map factsOf) entryId :=
    funext (activelyRow0Anchored_eq b entryId)
  have hpc : ∀ r, (b.srcs.any fun s => s.regionId == r && (compile s).adjPorts.length == 1) =
      ((b.srcs.map factsOf).any fun f => f.id == r && f.adjCount == 1) := by
    intro r
    simp only [List.any_map, Function.comp_def, CompiledSemRegion.adjPorts, adjPorts_effects,
      compile_anchorEff]
    rfl
  have hls : (b.srcs.all fun s => (scanRegionOps (chainedF (b.srcs.map factsOf)) s).lookupSafe) =
      ((b.srcs.map factsOf).all fun f => f.noField && f.links.all (linkOk (chainedF (b.srcs.map factsOf)))) := by
    simp only [List.all_map, Function.comp_def, scanRegionOps_lookupSafe]
    rfl
  simp only [hch, han, hpc, hls, List.all_map, List.any_map, List.map_map, Function.comp_def]
  rfl

/-! ## 5. One row-0 call a target, over facts -/

/-- `regionCallees` over facts. -/
def calleesF (fs : List RegionFacts) (f : RegionFacts) : List Nat :=
  f.callees ++ f.r0calls ++ (if f.selfCall then [f.id] else []) ++
    (if f.dynamic then fs.map (·.id) else [])

/-- `reachableRegions` over facts. -/
def reachableF (fs : List RegionFacts) (entry : Nat) : List Nat :=
  (List.range fs.length).foldl
    (fun acc _ =>
      (acc ++ fs.flatMap fun f => if acc.contains f.id then calleesF fs f else []).eraseDups)
    [entry]

/-- `row0Once` over facts. -/
def row0OnceF (fs : List RegionFacts) (entry : Nat) : Bool :=
  let reach := reachableF fs entry
  let gs := fs.filter fun f => reach.contains f.id
  let issued := gs.flatMap fun f => f.r0calls.map fun t => (f.id, t)
  let entryCalled := gs.any fun f => (calleesF fs f).contains entry
  issued.all fun (s, t) => s == entry && !entryCalled && (issued.filter (·.2 == t)).length == 1

theorem regionCallees_eq (b : SemBook) (s : SemSrc) :
    regionCallees b s = calleesF (b.srcs.map factsOf) (factsOf s) := by
  unfold regionCallees calleesF
  simp only [List.map_map, Function.comp_def]
  rfl

theorem reachableRegions_eq (b : SemBook) (entry : Nat) :
    reachableRegions b entry = reachableF (b.srcs.map factsOf) entry := by
  unfold reachableRegions reachableF
  simp only [List.length_map, List.flatMap_map, regionCallees_eq]
  rfl

/-- **The one-row-0-call condition of a book is the condition over its regions' facts.** -/
theorem row0Once_eq_facts (b : SemBook) (entry : Nat) :
    row0Once b entry = row0OnceF (b.srcs.map factsOf) entry := by
  unfold row0Once row0OnceF
  simp only [reachableRegions_eq, List.filter_map, List.flatMap_map, List.any_map, Function.comp_def,
    regionCallees_eq]
  rfl

/-- What the executor and the book soundness theorem need of a book's anchors: the anchor gate
and one row-0 call a target, over facts. -/
def acceptsFacts (fs : List RegionFacts) (entry : Nat) : Bool :=
  checkFacts fs entry && row0OnceF fs entry

/-- **A book whose regions' facts pass `acceptsFacts` passes `checkBookAnchors` and `row0Once`.**
A book discharges it by `decide +kernel` on its facts, which compiles no region. -/
theorem anchors_of_facts (b : SemBook) (entry : Nat)
    (h : acceptsFacts (b.srcs.map factsOf) entry = true) :
    checkBookAnchors b entry = true ∧ row0Once b entry = true := by
  simp only [acceptsFacts, Bool.and_eq_true] at h
  exact ⟨(checkBookAnchors_eq_facts b entry).trans h.1, (row0Once_eq_facts b entry).trans h.2⟩

/-- The facts of a book's regions laid end to end are the parts' facts laid end to end. -/
theorem facts_append (xs ys : List SemSrc) :
    (xs ++ ys).map factsOf = xs.map factsOf ++ ys.map factsOf := List.map_append

end PanZk.Zkvm.SemBookFacts

#assert_std_axioms
  PanZk.Zkvm.SemBookFacts.compile_anchorEff
  PanZk.Zkvm.SemBookFacts.scanRegionOps_lookupSafe
  PanZk.Zkvm.SemBookFacts.checkBookAnchors_eq_facts
  PanZk.Zkvm.SemBookFacts.row0Once_eq_facts
  PanZk.Zkvm.SemBookFacts.anchors_of_facts
