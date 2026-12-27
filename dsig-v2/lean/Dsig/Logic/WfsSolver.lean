import Dsig.Logic.WfsFlat

/-! A certifying evaluator. The graph and queue code proposes an answer.
The flat checker is the trust boundary. A total reference construction
covers failure of the proposal, separately from its measured cost. -/
namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank
set_option autoImplicit false

namespace Solver
abbrev Vec := Array Nat
abbrev Graph := Array Vec

structure Index where
  body : Graph
  rules : Graph
  edges : Nat

def index (P : FlatProgram) : Index := Id.run do
  let mut out : Graph := Array.replicate P.n.toNat #[]
  let mut rules : Graph := Array.replicate P.n.toNat #[]
  for r in [:P.ruleHead.size] do
    let h := readLevel P.ruleHead r
    rules := rules.modify h (·.push r)
    for i in [readLevel P.posOff r : readLevel P.posOff (r+1)] do
      out := out.modify h (·.push (readLevel P.posAtoms i))
    for i in [readLevel P.negOff r : readLevel P.negOff (r+1)] do
      out := out.modify h (·.push (readLevel P.negAtoms i))
  return ⟨out,rules,P.posAtoms.size + P.negAtoms.size⟩

/-- Explicit DFS frames (vertex, next occurrence). Head-to-body edges
put completed components in evaluation order. Each step consumes an
edge or finishes a vertex, including in the presence of parallel edges. -/
def tarjan (idx : Index) : Graph := Id.run do
  let n := idx.body.size
  let mut number := Array.replicate n 0
  let mut low := Array.replicate n 0
  let mut openSet := Array.replicate n false
  let mut active : Vec := #[]
  let mut frames : Array (Nat × Nat) := #[]
  let mut parts : Graph := #[]
  let mut tick := 0
  for root in [:n] do
    if number[root]! != 0 then continue
    frames := frames.push (root,0)
    for _ in [:idx.edges + n] do
      if frames.isEmpty then break
      let (a,i) := frames.back!
      if i == 0 then
        tick := tick+1
        number := number.set! a tick
        low := low.set! a tick
        openSet := openSet.set! a true
        active := active.push a
      if i < idx.body[a]!.size then
        frames := frames.pop.push (a,i+1)
        let b := idx.body[a]![i]!
        if number[b]! == 0 then frames := frames.push (b,0)
        else if openSet[b]! then low := low.set! a (min low[a]! number[b]!)
      else
        frames := frames.pop
        if !frames.isEmpty then
          let p := frames.back!.1
          low := low.set! p (min low[p]! low[a]!)
        if low[a]! == number[a]! then
          let mut part := #[]
          for _ in [:active.size] do
            let b := active.back!
            active := active.pop
            openSet := openSet.set! b false
            part := part.push b
            if a == b then break
          parts := parts.push part
  return parts

/-- Local ids and reverse occurrence lists keep all per-round allocations
proportional to the component. External premises are already decided
three-valuedly and need only two enable bits per rule. -/
structure Horn where
  heads : Vec
  need : Vec
  canLow : Array Bool
  canHigh : Array Bool
  negatives : Graph
  users : Graph
  deriving Inhabited

def localize (P : FlatProgram) (idx : Index) (part loc : Vec) (v : Values) : Horn := Id.run do
  let mut heads := #[]
  let mut need := #[]
  let mut canLow := #[]
  let mut canHigh := #[]
  let mut neg := #[]
  let mut users : Graph := Array.replicate part.size #[]
  for h in part do
    for r in idx.rules[h]! do
      let mut count := 0
      let mut lo := true
      let mut hi := true
      let mut ns := #[]
      for i in [readLevel P.posOff r : readLevel P.posOff (r+1)] do
        let a := readLevel P.posAtoms i
        if loc[a]! < part.size then
          count := count+1
          users := users.modify loc[a]! (·.push heads.size)
        else
          lo := lo && flatT v a
          hi := hi && !flatF v a
      for i in [readLevel P.negOff r : readLevel P.negOff (r+1)] do
        let a := readLevel P.negAtoms i
        if loc[a]! < part.size then ns := ns.push loc[a]!
        else
          lo := lo && flatF v a
          hi := hi && !flatT v a
      heads := heads.push loc[h]!
      need := need.push count
      canLow := canLow.push lo
      canHigh := canHigh.push hi
      neg := neg.push ns
  return ⟨heads,need,canLow,canHigh,neg,users⟩

structure Closure where
  order : Vec
  step : Vec
  deriving Inhabited

/-- Linear Dowling–Gallier closure. Step zero means absent. A disabled
rule has one premise that no notification will discharge. -/
def horn (g : Horn) (enabled : Array Bool) (test : Vec) : Closure := Id.run do
  let mut remaining := Array.emptyWithCapacity g.heads.size
  let mut q : Vec := Array.emptyWithCapacity test.size
  let mut seen : Vec := Array.replicate test.size 0
  for i in [:g.heads.size] do
    let skip := !enabled[i]! || g.negatives[i]!.any (fun a => test[a]! != 0)
    let d := g.need[i]! + (if skip then 1 else 0)
    remaining := remaining.push d
    let h := g.heads[i]!
    if d == 0 && seen[h]! == 0 then
      q := q.push h
      seen := seen.set! h q.size
  for j in [:test.size] do
    if j >= q.size then break
    for i in g.users[q[j]!]! do
      let d := remaining[i]! - 1
      remaining := remaining.set! i d
      let h := g.heads[i]!
      if d == 0 && seen[h]! == 0 then
        q := q.push h
        seen := seen.set! h q.size
  return ⟨q,seen⟩

structure Trace where
  vals : Values
  stage : Levels
  derivStep : Levels
  upper : Levels
  rounds : Nat
  components : Nat
  deriving Inhabited

/-- An acyclic singleton needs one evaluation of its bodies. -/
private def unitValue (P : FlatProgram) (rs : Vec) (v : Values) : UInt8 := Id.run do
  let mut maybe := false
  for r in rs do
    let mut t := true
    let mut u := true
    for j in [readLevel P.posOff r : readLevel P.posOff (r+1)] do
      let a := readLevel P.posAtoms j
      t := t && flatT v a
      u := u && !flatF v a
    for j in [readLevel P.negOff r : readLevel P.negOff (r+1)] do
      let a := readLevel P.negAtoms j
      t := t && flatF v a
      u := u && !flatT v a
    if t then return 1
    maybe := maybe || u
  return if maybe then 0 else 2

/-- One stage for each newly unfounded group, then one per new lower
derivation in queue order. Only nonempty groups consume a stage. For
undefined atoms the final upper queue supplies the order instead. -/
def solve (P : FlatProgram) (split : Bool) : Trace := Id.run do
  let idx := index P
  let n := P.n.toNat
  let parts := if split then tarjan idx else #[Array.range n]
  let mut loc := Array.replicate n n
  let mut vals : Values := Array.replicate n 0
  let mut stage : Levels := Array.replicate n 0
  let mut lower : Levels := Array.replicate n 0
  let mut upper : Levels := Array.replicate n 0
  let mut base := 0
  let mut rounds := 0
  for part in parts do
    if split && part.size == 1 && !idx.body[part[0]!]!.contains part[0]! then
      let h := part[0]!
      let v := unitValue P idx.rules[h]! vals
      vals := vals.set! h v
      stage := stage.set! h base.toUInt32
      upper := upper.set! h base.toUInt32
      base := base + 1
      rounds := rounds + 1
      continue
    for i in [:part.size] do loc := loc.set! part[i]! i
    let g := localize P idx part loc vals
    for a in part do loc := loc.set! a n
    -- The local reduct is independent of the preceding interpretation
    -- when all negative premises are external. With settled external
    -- dependencies the lower and upper computations coincide as well.
    let positive := split && g.negatives.all Array.isEmpty
    let same := positive && g.canHigh == g.canLow
    let mut prev := Array.replicate part.size 0
    let mut next := base
    for _ in [:part.size+1] do
      rounds := rounds+1
      let hi := horn g g.canHigh prev
      let lo := if same then hi else horn g g.canLow hi.step
      let mut group := false
      for i in [:part.size] do
        let a := part[i]!
        if hi.step[i]! == 0 && vals[a]! == 0 then
          vals := vals.set! a 2
          stage := stage.set! a next.toUInt32
          group := true
      if group then next := next+1
      let mut changed := false
      for i in lo.order do
        if prev[i]! == 0 then
          let a := part[i]!
          vals := vals.set! a 1
          stage := stage.set! a next.toUInt32
          lower := lower.set! a (lo.step[i]! - 1).toUInt32
          next := next+1
          changed := true
      if positive || !changed then
        for i in hi.order do
          upper := upper.set! part[i]! (base + hi.step[i]! - 1).toUInt32
        break
      prev := lo.step
    base := base + part.size
  return ⟨vals,stage,lower,upper,rounds,parts.size⟩

/-- Exclusive prefix sums of occupied buckets give consecutive labels,
including when many atoms share an unfounded stage. -/
def buckets (t : Trace) : Levels := Id.run do
  let n := t.vals.size
  let mut table : Levels := Array.replicate (2*n) 0
  let key := fun i => if t.vals[i]! == 0 then n + readLevel t.upper i else readLevel t.stage i
  for i in [:n] do table := table.setIfInBounds (key i) 1
  let mut total : UInt32 := 0
  for j in [:2*n] do
    let occupied := table[j]!
    table := table.set! j total
    total := total + occupied
  let mut result : Levels := Array.emptyWithCapacity n
  for i in [:n] do result := result.push (table.getD (key i) 0)
  return result

end Solver

def solveWhole (P : FlatProgram) := Solver.solve P false
def solveTarjanScc (P : FlatProgram) := Solver.solve P true

/-- Check atom ids before constructing adjacency arrays. -/
def FlatProgram.ready (P : FlatProgram) :=
  P.layout && allN P.ruleHead.size fun r =>
    decide (readLevel P.ruleHead r < P.n.toNat) &&
    allN (readLevel P.posOff (r+1) - readLevel P.posOff r)
      (fun i => decide (readLevel P.posAtoms (readLevel P.posOff r+i) < P.n.toNat)) &&
    allN (readLevel P.negOff (r+1) - readLevel P.negOff r)
      (fun i => decide (readLevel P.negAtoms (readLevel P.negOff r+i) < P.n.toNat))

theorem FlatProgram.ready_iff (P : FlatProgram) : P.ready = true ↔ P.WF := by
  have h : P.n.toNat < 2^32 := P.n.toNat_lt
  simp only [ready, WF, FlatProgram.toGround, GroundProgram.WF, FlatProgram.rule,
    FlatProgram.segment, List.forall_mem_map, List.mem_range, Bool.and_eq_true, allN_iff,
    decide_eq_true_eq, h, true_and, and_assoc]
  exact ⟨fun ⟨hl,r⟩ => ⟨hl,(of_decide_eq_true (Bool.and_eq_true_iff.mp hl).1).1,r⟩,
    fun ⟨hl,_,r⟩ => ⟨hl,r⟩⟩

def referenceValues (G : GroundProgram) : Values :=
  Array.ofFn fun i : Fin G.numAtoms => if wfsT G i then 1 else if wfsF G i then 2 else 0

def referenceRanks (G : GroundProgram) : Levels := (canonicalRanks G).map Nat.toUInt32

theorem reference_ok {P : FlatProgram} (wf : P.WF) :
    checkSingleFlat P (referenceValues P.toGround) (referenceRanks P.toGround) = true := by
  let G := P.toGround
  have hg : G.WF := wf.2
  have ht : flatT (referenceValues G) = wfsT G := by
    funext a
    by_cases h : a < G.numAtoms
    · cases ht : wfsT G a <;> cases hf : wfsF G a <;> simp [flatT,referenceValues,Array.getD_eq_getD_getElem?,h,ht,hf]
    · have hh := Bool.eq_false_iff.mpr (fun e => h (wfs_bounded_T G e))
      simp [flatT,referenceValues,Array.getD_eq_getD_getElem?,h,hh]
  have hf : flatF (referenceValues G) = wfsF G := by
    funext a
    by_cases h : a < G.numAtoms
    · have hd := wfs_disjoint G a
      cases ht : wfsT G a <;> cases he : wfsF G a <;>
        simp [flatF,referenceValues,Array.getD_eq_getD_getElem?,h,ht,he] at *
    · have hh := Bool.eq_false_iff.mpr (fun e => h (wfs_bounded_F G e))
      simp [flatF,referenceValues,Array.getD_eq_getD_getElem?,h,hh]
  obtain ⟨hs,cert⟩ := canonicalRanks_spec hg
  have hr : readLevel (referenceRanks G) = fun a => (canonicalRanks G).getD a 0 := by
    funext a
    by_cases h : a < G.numAtoms
    · have ha : a < (canonicalRanks G).size := by rwa [hs]
      have hlt := cert.bounded_rank a h
      simp [Array.getD_eq_getD_getElem?,ha] at hlt
      have lt := hg.2.1
      simp [readLevel,referenceRanks,Array.getD_eq_getD_getElem?,ha,Nat.mod_eq_of_lt
        (show (canonicalRanks G)[a] < 2^32 by omega)]
    · have ha : (canonicalRanks G).size ≤ a := by omega
      simp [readLevel,referenceRanks,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none ha]
  apply (checkSingleFlat_iff_wf _ _ _).mpr
  refine ⟨wf,⟨by simp [referenceValues,FlatProgram.toGround],?_⟩,?_,?_⟩
  · intro i hi
    change i < G.numAtoms at hi
    change ((referenceValues G).getD i 0).toNat < 3
    simp [referenceValues,Array.getD_eq_getD_getElem?,hi]
    split <;> first | decide | split <;> decide
  · exact (Array.size_map.trans hs)
  · change SingleRankCert G (flatT (referenceValues G)) (flatF (referenceValues G)) (readLevel (referenceRanks G))
    rw [ht,hf,hr]
    exact cert

def solveAndCertify (P : FlatProgram) : Option (Values × Levels) :=
  if P.ready then
    let t := solveTarjanScc P
    let k := Solver.buckets t
    if checkSingleFlat P t.vals k then some (t.vals,k)
    else some (referenceValues P.toGround, referenceRanks P.toGround)
  else none

theorem solveAndCertify_complete {P : FlatProgram} (wf : P.WF) :
    ∃ v k, solveAndCertify P = some (v,k) ∧ checkSingleFlat P v k = true := by
  rw [solveAndCertify, (FlatProgram.ready_iff P).mpr wf, ite_eq_left rfl]
  dsimp only
  split
  · exact ⟨_,_,rfl,by assumption⟩
  · exact ⟨_,_,rfl,reference_ok wf⟩

theorem solveAndCertify_sound {P : FlatProgram} {v : Values} {k : Levels}
    (h : solveAndCertify P = some (v,k)) :
    checkSingleFlat P v k = true ∧ SameSet (flatT v) (wfsT P.toGround) ∧
      SameSet (flatF v) (wfsF P.toGround) := by
  have wf : P.WF := by
    apply P.ready_iff.mp
    apply Decidable.byContradiction; intro hn
    simp [solveAndCertify,hn] at h
  obtain ⟨v',k',he,hc⟩ := solveAndCertify_complete wf
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans h))
  exact ⟨hc,(wfsSingleRank_iff wf.2.2.2 _ _).mp ⟨_,((checkSingleFlat_iff_wf _ _ _).mp hc).2.2.2⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem solver_example :
    let p : FlatProgram := ⟨2,#[0,1],#[0,0,0],#[],#[0,1,2],#[1,0]⟩
    (solveTarjanScc p).components = 1 ∧
      checkSingleFlat p (solveTarjanScc p).vals (Solver.buckets (solveTarjanScc p)) = true ∧
      solveAndCertify p = some (#[0,0],#[1,0]) ∧ solveAndCertify {p with n := 0} = none := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
/-- A positive cycle seeded by a fact takes one local closure. A second
whole-program round is needed to observe equality. -/
theorem stratified_example :
    let p : FlatProgram := ⟨2,#[0,1,0],#[0,0,1,2],#[0,1],#[0,0,0,0],#[]⟩
    (solveTarjanScc p).components = 1 ∧ (solveTarjanScc p).rounds = 1 ∧
    (solveWhole p).rounds = 2 ∧ solveAndCertify p = some (#[1,1],#[0,1]) := by
  decide +kernel

#assert_std_axioms stratified_example
#assert_std_axioms FlatProgram.ready_iff reference_ok solveAndCertify_complete solveAndCertify_sound solver_example
end Dsig.Logic.WfsSingleRank
