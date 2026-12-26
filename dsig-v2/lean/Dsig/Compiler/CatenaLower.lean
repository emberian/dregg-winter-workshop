import Dsig.Compiler.WRegionOpt

/-! # `Dsig.Compiler.CatenaLower`: Catena programs to `WRegion`

**Part I** is a small graph language, `CoreGraph`: word operations, conditionals, counted loops, RAM
and table reads on a list of hyperedges, with an evaluator `evalCoreGraph`. `lowerCoreToWRegion` turns
such a graph into a `WRegion`, and `lowerCatenaToWRegion_sound` says a run of the graph is a run of the
region.

**Part II** is what `dsigc` runs. It takes the graphs the upstream `catena-lang` compiler hands to its
own code generator (`report.unpacked_products`), classifies each operation by name and type, and
follows upstream code generation: `lowerCatenaProgToWRegion` and `lowerCatenaProgToWeldRegion` build a
region, `evalCatenaProgMem` computes with hardware integers and floats.

Part II does not go through `CoreGraph`, and no theorem covers its reading of upstream operations or
its float circuits: upstream has no formal semantics to state one against. The tests of
`crates/dsig-catena` compare the lowered regions with `evalCatenaProgMem`, bit for bit. What is proved
starts at the `WRegion` it builds: `Opt.optimize_eval`, `wregionToWeldRegion_sound`, and the circuit
theorems of `Dsig.Hypergraph.WeldSound`.
-/

namespace Dsig.Compiler.CatenaLower

open Dsig.Compiler.WRegion
open Dsig.Hypergraph.Weld

set_option autoImplicit false

/-! ## Part I: `CoreGraph` and its lowering -/

mutual
/-- Operations of a `CoreGraph`. -/
inductive CoreOp where
  | const64 (c : Word64)
  | bin (op : WBinOp)
  | cmp (op : WCmpOp)
  | shift (op : WShiftOp) (k : Nat)
  | assertNz
  | ramLoad
  | ramStore
  | shoutRead (tableId : Nat)
  | ifElse (thenG elseG : CoreGraph)
  | foldStatic (trip : Nat) (bodyG : CoreGraph)

/-- One operation, from the nodes `srcs` to the nodes `tgts`. -/
inductive CoreEdge where
  | mk (op : CoreOp) (srcs : List Nat) (tgts : List Nat)

/-- A graph with its edges in evaluation order. Nodes `0 ..< numInputs` are the inputs. -/
inductive CoreGraph where
  | mk (numInputs : Nat) (edges : List CoreEdge) (outputs : List Nat)
end

def CoreEdge.op : CoreEdge → CoreOp | .mk op _ _ => op
def CoreEdge.srcs : CoreEdge → List Nat | .mk _ s _ => s
def CoreEdge.tgts : CoreEdge → List Nat | .mk _ _ t => t
def CoreGraph.numInputs : CoreGraph → Nat | .mk n _ _ => n
def CoreGraph.edges : CoreGraph → List CoreEdge | .mk _ es _ => es
def CoreGraph.outputs : CoreGraph → List Nat | .mk _ _ os => os

/-- Node-index -> `WPort` environment maintained during lowering. -/
abbrev PortEnv := List (Nat × WPort)

def lookupPort (env : PortEnv) (nid : Nat) : Option WPort :=
  (env.find? (·.1 == nid)).map (·.2)

def initPortEnv (n : Nat) : PortEnv :=
  (List.range n).map fun i => (i, WPort.inp i)

/-- Node-index -> runtime `WVal` environment maintained by direct graph semantics. -/
abbrev ValEnv := List (Nat × WVal)

def lookupVal (env : ValEnv) (nid : Nat) : Option WVal :=
  (env.find? (·.1 == nid)).map (·.2)

def initValEnv (ins : List WVal) : ValEnv :=
  ins.zipIdx.map fun (v, i) => (i, v)

def bindTargets (env : ValEnv) (tgts : List Nat) (vs : List WVal) : Option ValEnv :=
  if tgts.length = vs.length then
    some ((tgts.zip vs) ++ env)
  else none

def bindTargetPorts (env : PortEnv) (nodeIdx : Nat) (tgts : List Nat) : PortEnv :=
  (tgts.zipIdx.map fun (nid, k) => (nid, WPort.out nodeIdx k)) ++ env

/-- Output arity of a `CoreOp`. -/
def CoreOp.outArity : CoreOp → Nat
  | .const64 _ | .bin _ | .cmp _ | .shift _ _ | .ramLoad | .shoutRead _ => 1
  | .assertNz | .ramStore => 0
  | .ifElse t _ => t.outputs.length
  | .foldStatic _ b => b.outputs.length

mutual
/-- Run a `CoreGraph` on 64-bit words and an execution state. -/
def evalCoreGraph : CoreGraph → List WVal → WExecState → Option (List WVal × WExecState)
  | .mk numInputs edges outputs, ins, st =>
    if ins.length = numInputs then
      match evalCoreEdges edges (initValEnv ins) st with
      | none => none
      | some (env', st') =>
        match outputs.mapM (lookupVal env') with
        | none => none
        | some os => some (os, st')
    else none

def evalCoreEdges : List CoreEdge → ValEnv → WExecState → Option (ValEnv × WExecState)
  | [], env, st => some (env, st)
  | e :: es, env, st =>
    match evalCoreEdge e env st with
    | none => none
    | some (env1, st1) => evalCoreEdges es env1 st1

def evalCoreEdge : CoreEdge → ValEnv → WExecState → Option (ValEnv × WExecState)
  | .mk op srcs tgts, env, st =>
    match srcs.mapM (lookupVal env) with
    | none => none
    | some svs =>
      if tgts.length = op.outArity then
        match evalCoreOp op svs st with
        | none => none
        | some (ovs, st') =>
          match bindTargets env tgts ovs with
          | none => none
          | some env' => some (env', st')
      else none

def evalCoreOp : CoreOp → List WVal → WExecState → Option (List WVal × WExecState)
  | .const64 c, [], st => some ([.w64 c], st)
  | .bin bop, [x, y], st => some ([.w64 (bop.eval x.asWord64 y.asWord64)], st)
  | .cmp cop, [x, y], st => some ([.w64 (if cop.eval x.asWord64 y.asWord64 then 1#64 else 0#64)], st)
  | .shift sop k, [x], st => if k < 64 then some ([.w64 (sop.eval x.asWord64 k)], st) else none
  | .assertNz, [c], st => if c.asWord64 == 0#64 then none else some ([], st)
  | .ramLoad, [lv, av], st =>
    let isLive := lv.asBool
    let addrW := av.asWord64
    let v := if isLive then st.ram addrW else 0#64
    some ([.w64 v], { st with ramTrace := st.ramTrace ++ [⟨false, isLive, addrW, v⟩] })
  | .ramStore, [lv, av, vv], st =>
    let isLive := lv.asBool
    let addrW := av.asWord64
    let valW := vv.asWord64
    let ram' := if isLive then (fun a => if a = addrW then valW else st.ram a) else st.ram
    some ([], { st with ram := ram', ramTrace := st.ramTrace ++ [⟨true, isLive, addrW, valW⟩] })
  | .shoutRead tid, [lv, iv], st =>
    let isLive := lv.asBool
    let idxW := iv.asWord64
    if !isLive then
      some ([.w64 0#64], { st with shoutTrace := st.shoutTrace ++ [⟨tid, false, idxW, 0#64⟩] })
    else
      match st.tables[tid]? with
      | none => none
      | some tbl =>
        match tbl[idxW.toNat]? with
        | none => none
        | some v => some ([.w64 v], { st with shoutTrace := st.shoutTrace ++ [⟨tid, true, idxW, v⟩] })
  | .ifElse tG eG, p :: args, st =>
    if p.asWord64 != 0#64 then evalCoreGraph tG args st else evalCoreGraph eG args st
  | .foldStatic trip bG, args, st =>
    iterateW (fun xs s => evalCoreGraph bG xs s) trip args st
  | _, _, _ => none
end

def lookupPortM (env : PortEnv) (nid : Nat) : Except String WPort :=
  match lookupPort env nid with
  | some p => .ok p
  | none => .error s!"catena node {nid} undriven"

mutual
/-- The `WRegion` of a `CoreGraph`, one node per edge. -/
def lowerCoreToWRegion : CoreGraph → Except String WRegion
  | .mk numInputs edges outputs => do
    let (nodes, env') ← lowerCoreEdges edges (initPortEnv numInputs) 0
    let outs ← outputs.mapM (lookupPortM env')
    pure (.mk (List.replicate numInputs .word64) nodes outs)

def lowerCoreEdges : List CoreEdge → PortEnv → Nat → Except String (List WNode × PortEnv)
  | [], env, _ => .ok ([], env)
  | e :: es, env, idx => do
    let n ← lowerCoreEdge e env
    let env1 := bindTargetPorts env idx e.tgts
    let (rest, envFinal) ← lowerCoreEdges es env1 (idx + 1)
    pure (n :: rest, envFinal)

def lowerCoreEdge : CoreEdge → PortEnv → Except String WNode
  | .mk op srcs tgts, env =>
    match srcs.mapM (lookupPortM env) with
    | .error e => .error e
    | .ok sp =>
      if tgts.length ≠ op.outArity then
        .error "catena edge target arity mismatch"
      else
        lowerCoreOp op sp

def lowerCoreOp : CoreOp → List WPort → Except String WNode
  | .const64 c, [] => .ok (.const64 c)
  | .bin bop, [a, b] => .ok (.binOp bop a b)
  | .cmp cop, [a, b] => .ok (.cmpOp cop a b)
  | .shift sop k, [a] => .ok (.shiftConst sop a k)
  | .assertNz, [c] => .ok (.assertNz c)
  | .ramLoad, [lv, av] => .ok (.ramLoad lv av)
  | .ramStore, [lv, av, vv] => .ok (.ramStore lv av vv)
  | .shoutRead tid, [lv, iv] => .ok (.shoutRead tid lv iv)
  | .ifElse tG eG, p :: args =>
    match lowerCoreToWRegion tG with
    | .error e => .error e
    | .ok wt =>
      match lowerCoreToWRegion eG with
      | .error e => .error e
      | .ok we => .ok (.gamma p args wt we)
  | .foldStatic trip bG, args =>
    match lowerCoreToWRegion bG with
    | .error e => .error e
    | .ok wb => .ok (.theta trip args wb)
  | _, _ => .error "catena edge source arity mismatch"
end

/-- Environment agreement invariant between `ValEnv` (direct Catena graph semantics) and
`(PortEnv, ins, vals)` (lowered `WRegion` evaluation). -/
def EnvRel (ins : List WVal) (vals : List (List WVal)) (venv : ValEnv) (penv : PortEnv) : Prop :=
  ∀ nid p, lookupPort penv nid = some p →
    ∃ v, lookupVal venv nid = some v ∧ getWVal ins vals p = some v

private theorem envRel_init (ins : List WVal) :
    EnvRel ins [] (initValEnv ins) (initPortEnv ins.length) := by
  intro nid p hp
  unfold lookupPort initPortEnv at hp
  cases hfind : ((List.range ins.length).map fun i => (i, WPort.inp i)).find? (·.1 == nid) with
  | none => rw [hfind] at hp; cases hp
  | some pr =>
    rw [hfind] at hp
    simp only [Option.map_some, Option.some.injEq] at hp
    subst hp
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    simp only [List.mem_map, List.mem_range] at hmem
    obtain ⟨i, hi, heq⟩ := hmem
    cases heq
    simp only at hpred
    subst hpred
    refine ⟨ins[i]'hi, ?_, ?_⟩
    · unfold lookupVal initValEnv
      suffices ∀ (xs : List WVal) (base j : Nat) (hj : j < xs.length),
          ((xs.zipIdx base).map fun (v, idx) => (idx, v)).find? (·.1 == base + j) = some (base + j, xs[j]'hj) by
        have h0 := this ins 0 i hi
        simp only [Nat.zero_add] at h0
        rw [h0]; rfl
      intro xs
      induction xs with
      | nil => intro _ j hj; simp at hj
      | cons x xs ih =>
        intro base j hj
        cases j with
        | zero => simp [List.zipIdx_cons]
        | succ j' =>
          have hne : (base == base + (j' + 1)) = false := beq_false_of_ne (by omega)
          simp only [List.zipIdx_cons, List.map_cons, List.find?_cons, hne]
          have hrec := ih (base + 1) j' (by simp at hj; omega)
          have hadd : base + 1 + j' = base + (j' + 1) := by omega
          rw [hadd] at hrec
          exact hrec
    · simp [getWVal, hi]

private theorem getWVal_append (ins : List WVal) (vals : List (List WVal)) (o : List WVal) (p : WPort)
    (v : WVal) (h : getWVal ins vals p = some v) :
    getWVal ins (vals ++ [o]) p = some v := by
  cases p with
  | inp i => exact h
  | out n k =>
    simp only [getWVal, bind, Option.bind] at h ⊢
    cases hn : vals[n]? with
    | none => rw [hn] at h; cases h
    | some row =>
      have hlt : n < vals.length := by
        by_cases hc : n < vals.length
        · exact hc
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hn; cases hn
      rw [List.getElem?_append_left hlt, hn]
      rw [hn] at h
      exact h

private theorem envRel_bind_targets
    (ins : List WVal) (vals : List (List WVal)) (venv : ValEnv) (penv : PortEnv)
    (tgts : List Nat) (ovs : List WVal) (hlen : tgts.length = ovs.length)
    (hrel : EnvRel ins vals venv penv) :
    EnvRel ins (vals ++ [ovs]) ((tgts.zip ovs) ++ venv) (bindTargetPorts penv vals.length tgts) := by
  intro nid p hp
  unfold lookupPort bindTargetPorts at hp
  rw [List.find?_append] at hp
  cases hhead : (tgts.zipIdx.map fun (nid, k) => (nid, WPort.out vals.length k)).find? (·.1 == nid) with
  | some pr =>
    rw [hhead] at hp
    simp only [Option.some_or, Option.map_some, Option.some.injEq] at hp
    subst hp
    have H : ∀ (ts : List Nat) (os : List WVal) (base : Nat) (hlo : ts.length = os.length)
        (hmatch : ∀ j < os.length, os[j]? = ovs[base + j]?) (pr : Nat × WPort),
        (ts.zipIdx base |>.map fun (x, k) => (x, WPort.out vals.length k)).find? (·.1 == nid) = some pr →
        ∃ v, ((ts.zip os) ++ venv).find? (·.1 == nid) = some (nid, v) ∧
          getWVal ins (vals ++ [ovs]) pr.2 = some v := by
      intro ts
      induction ts with
      | nil => intro os _ _ _ _ hf; simp only [List.zipIdx, List.map_nil, List.find?_nil] at hf; cases hf
      | cons t ts ih =>
        intro os base hlo hmatch pr hf
        cases os with
        | nil => simp at hlo
        | cons o os =>
          simp only [List.zipIdx_cons, List.map_cons, List.find?_cons, List.zip_cons_cons,
            List.cons_append] at hf ⊢
          cases hteq : (t == nid) with
          | true =>
            simp only [hteq, Option.some.injEq] at hf
            subst hf
            have htn : t = nid := eq_of_beq hteq
            subst htn
            refine ⟨o, by simp, ?_⟩
            have h0 := hmatch 0 (by simp)
            simp only [List.getElem?_cons_zero, Nat.add_zero] at h0
            simp only [getWVal, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, bind, Option.bind]
            exact h0.symm
          | false =>
            simp only [hteq] at hf ⊢
            refine ih os (base + 1) (by simp at hlo; omega) ?_ pr hf
            intro j hj
            have hm := hmatch (j + 1) (by simp; omega)
            simp only [List.getElem?_cons_succ] at hm
            have hadd : base + (j + 1) = base + 1 + j := by omega
            rw [hadd] at hm
            exact hm
    obtain ⟨v, hv1, hv2⟩ := H tgts ovs 0 hlen (fun j _ => by simp) pr hhead
    exact ⟨v, by unfold lookupVal; rw [hv1]; rfl, hv2⟩
  | none =>
    rw [hhead] at hp
    simp only [Option.none_or] at hp
    have hnotin : ∀ t ∈ tgts, (t == nid) = false := by
      intro t ht
      by_cases hbt : (t == nid) = true
      · exfalso
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
        have hmem : (tgts[k]'hk, WPort.out vals.length k) ∈
            (tgts.zipIdx.map fun (x, k) => (x, WPort.out vals.length k)) := by
          refine List.mem_map.mpr ⟨(tgts[k]'hk, k), ?_, rfl⟩
          rw [List.mem_iff_getElem]
          exact ⟨k, by simp [hk], by simp⟩
        have hne := List.find?_eq_none.mp hhead _ hmem
        simp [hbt] at hne
      · cases h : (t == nid)
        · rfl
        · exact absurd h hbt
    have hzipNone : (tgts.zip ovs).find? (·.1 == nid) = none := by
      rw [List.find?_eq_none]
      intro pr hpr
      have hmem : pr.1 ∈ tgts := (List.of_mem_zip hpr).1
      simp [hnotin pr.1 hmem]
    obtain ⟨v, hv, hgv⟩ := hrel nid p hp
    refine ⟨v, ?_, getWVal_append ins vals ovs p v hgv⟩
    unfold lookupVal at hv ⊢
    rw [List.find?_append, hzipNone]
    simpa using hv

private theorem mapM_lookupPort_rel
    (ins : List WVal) (vals : List (List WVal)) (venv : ValEnv) (penv : PortEnv)
    (hrel : EnvRel ins vals venv penv) (srcs : List Nat) (ps : List WPort)
    (hmap : srcs.mapM (lookupPortM penv) = .ok ps) :
    ∃ svs, srcs.mapM (lookupVal venv) = some svs ∧ ps.mapM (getWVal ins vals) = some svs := by
  induction srcs generalizing ps with
  | nil =>
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hmap
    subst hmap
    exact ⟨[], rfl, rfl⟩
  | cons s ss ih =>
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure, lookupPortM] at hmap
    cases hp : lookupPort penv s with
    | none => rw [hp] at hmap; cases hmap
    | some p =>
      rw [hp] at hmap
      cases hrest : ss.mapM (lookupPortM penv) with
      | error e => rw [hrest] at hmap; cases hmap
      | ok ps' =>
        rw [hrest] at hmap; cases hmap
        obtain ⟨v, hv, hgv⟩ := hrel s p hp
        obtain ⟨svs', hsv, hpsv⟩ := ih ps' hrest
        refine ⟨v :: svs', ?_, ?_⟩
        · simp only [List.mapM_cons, bind, Option.bind, Pure.pure, hv, hsv]
        · simp only [List.mapM_cons, bind, Option.bind, Pure.pure, hgv, hpsv]

private theorem iterateW_congr
    (f g : List WVal → WExecState → Option (List WVal × WExecState))
    (hfg : ∀ xs st ys st', f xs st = some (ys, st') → g xs st = some (ys, st')) :
    ∀ n xs st ys st', iterateW f n xs st = some (ys, st') → iterateW g n xs st = some (ys, st')
  | 0, _, _, _, _, h => h
  | n + 1, xs, st, ys, st', h => by
    simp only [iterateW] at h ⊢
    cases h1 : f xs st with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h
      rw [hfg xs st p.1 p.2 h1]
      exact iterateW_congr f g hfg n p.1 p.2 ys st' h

private theorem evalWNodes_append_step (ns : List WNode) (ins : List WVal)
    (vals vals1 : List (List WVal)) (st st1 : WExecState) :
    ∀ (n : WNode) (o : List WVal) (st0 : WExecState),
      evalWNode n ins vals st true = some (o, st0) →
      evalWNodes ns ins (vals ++ [o]) st0 true = some (vals1, st1) →
      evalWNodes (n :: ns) ins vals st true = some (vals1, st1) := by
  intro n o st0 h1 h2
  simp only [evalWNodes, h1, h2]

mutual
/-- If `g` lowers to `wreg` and running `g` gives `outs` and the state `st'`, then so does running
`wreg`. When `g` stops, this says nothing about `wreg`. -/
theorem lowerCatenaToWRegion_sound :
    ∀ (g : CoreGraph) (wreg : WRegion),
      lowerCoreToWRegion g = .ok wreg →
      ∀ (ins : List WVal) (st : WExecState) (outs : List WVal) (st' : WExecState),
        evalCoreGraph g ins st = some (outs, st') →
        wreg.eval ins st true = some (outs, st')
  | .mk numInputs edges gOuts, wreg, hok, ins, st, outs, st', hev => by
    unfold lowerCoreToWRegion at hok
    simp only [bind, Except.bind, pure, Except.pure] at hok
    cases hle : lowerCoreEdges edges (initPortEnv numInputs) 0 with
    | error e => rw [hle] at hok; cases hok
    | ok pr =>
      rw [hle] at hok; dsimp only at hok
      cases houts : gOuts.mapM (lookupPortM pr.2) with
      | error e => rw [houts] at hok; cases hok
      | ok wouts =>
        rw [houts] at hok; cases hok
        unfold evalCoreGraph at hev
        split at hev
        · rename_i hlenIn
          cases he1 : evalCoreEdges edges (initValEnv ins) st with
          | none => rw [he1] at hev; cases hev
          | some ep =>
            rw [he1] at hev; dsimp only at hev
            cases he2 : gOuts.mapM (lookupVal ep.1) with
            | none => rw [he2] at hev; cases hev
            | some os =>
              rw [he2] at hev; cases hev
              have hrel0 : EnvRel ins [] (initValEnv ins) (initPortEnv numInputs) := by
                rw [← hlenIn]; exact envRel_init ins
              obtain ⟨vals', hwn, hrel'⟩ :=
                lowerCoreEdges_sound edges (initPortEnv numInputs) 0 pr.1 pr.2 hle
                  ins [] (initValEnv ins) st ep.1 ep.2 rfl hrel0 he1
              obtain ⟨svs, hsvs, hpsv⟩ := mapM_lookupPort_rel ins vals' ep.1 pr.2 hrel' gOuts wouts houts
              rw [he2] at hsvs; cases hsvs
              unfold WRegion.eval
              have hlenW : ins.length = (List.replicate numInputs WRegSort.word64).length := by
                simpa using hlenIn
              simp only [hlenW, ↓reduceIte, hwn, hpsv]
        · cases hev

theorem lowerCoreEdges_sound :
    ∀ (es : List CoreEdge) (penv : PortEnv) (idx : Nat) (nodes : List WNode) (penv' : PortEnv),
      lowerCoreEdges es penv idx = .ok (nodes, penv') →
      ∀ (ins : List WVal) (vals : List (List WVal)) (venv : ValEnv) (st : WExecState)
        (venv' : ValEnv) (st' : WExecState),
        idx = vals.length →
        EnvRel ins vals venv penv →
        evalCoreEdges es venv st = some (venv', st') →
        ∃ vals', evalWNodes nodes ins vals st true = some (vals', st') ∧
          EnvRel ins vals' venv' penv'
  | [], penv, _, nodes, penv', hok, _, vals, venv, st, venv', st', _, hrel, hev => by
    simp only [lowerCoreEdges, Except.ok.injEq, Prod.mk.injEq] at hok
    rcases hok with ⟨rfl, rfl⟩
    simp only [evalCoreEdges, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    exact ⟨vals, rfl, hrel⟩
  | e :: es, penv, idx, nodes, penv', hok, ins, vals, venv, st, venv', st', hidx, hrel, hev => by
    simp only [lowerCoreEdges, bind, Except.bind, pure, Except.pure] at hok
    cases hn : lowerCoreEdge e penv with
    | error err => rw [hn] at hok; cases hok
    | ok n =>
      rw [hn] at hok
      cases hrest : lowerCoreEdges es (bindTargetPorts penv idx e.tgts) (idx + 1) with
      | error err => rw [hrest] at hok; cases hok
      | ok pr =>
        rw [hrest] at hok; cases hok
        simp only [evalCoreEdges] at hev
        cases he1 : evalCoreEdge e venv st with
        | none => rw [he1] at hev; cases hev
        | some ep1 =>
          rw [he1] at hev
          dsimp only at hev
          obtain ⟨ovs, hlenOvs, hveq, hwne⟩ :=
            lowerCoreEdge_sound e penv n hn ins vals venv st ep1.1 ep1.2 hrel he1
          have hrel1 : EnvRel ins (vals ++ [ovs]) ep1.1 (bindTargetPorts penv idx e.tgts) := by
            rw [hveq, hidx]
            exact envRel_bind_targets ins vals venv penv e.tgts ovs hlenOvs hrel
          have hidx1 : idx + 1 = (vals ++ [ovs]).length := by simp [hidx]
          obtain ⟨vals', hrestW, hrel'⟩ :=
            lowerCoreEdges_sound es (bindTargetPorts penv idx e.tgts) (idx + 1) pr.1 pr.2 hrest
              ins (vals ++ [ovs]) ep1.1 ep1.2 venv' st' hidx1 hrel1 hev
          exact ⟨vals', evalWNodes_append_step pr.1 ins vals vals' st st' n ovs ep1.2 hwne hrestW, hrel'⟩

theorem lowerCoreEdge_sound :
    ∀ (e : CoreEdge) (penv : PortEnv) (n : WNode),
      lowerCoreEdge e penv = .ok n →
      ∀ (ins : List WVal) (vals : List (List WVal)) (venv : ValEnv) (st : WExecState)
        (venv1 : ValEnv) (st1 : WExecState),
        EnvRel ins vals venv penv →
        evalCoreEdge e venv st = some (venv1, st1) →
        ∃ ovs, e.tgts.length = ovs.length ∧
          venv1 = (e.tgts.zip ovs) ++ venv ∧
          evalWNode n ins vals st true = some (ovs, st1)
  | .mk op srcs tgts, penv, n, hok, ins, vals, venv, st, venv1, st1, hrel, hev => by
    unfold lowerCoreEdge at hok
    cases hsp : srcs.mapM (lookupPortM penv) with
    | error err => rw [hsp] at hok; cases hok
    | ok sp =>
      rw [hsp] at hok
      dsimp only at hok
      obtain ⟨svs, hsvs, hpsv⟩ := mapM_lookupPort_rel ins vals venv penv hrel srcs sp hsp
      unfold evalCoreEdge at hev
      rw [hsvs] at hev
      dsimp only at hev
      by_cases har : tgts.length ≠ op.outArity
      · simp [har] at hok
      · simp only [har, ↓reduceIte] at hok
        have hlenAr : tgts.length = op.outArity := Classical.not_not.mp har
        simp only [hlenAr, ↓reduceIte] at hev
        cases hop : evalCoreOp op svs st with
        | none => rw [hop] at hev; cases hev
        | some bp =>
          rw [hop] at hev
          dsimp only at hev
          unfold bindTargets at hev
          by_cases hlenBp : tgts.length = bp.1.length
          · simp only [hlenBp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            have hw := lowerCoreOp_sound op sp n hok ins vals svs st bp.1 bp.2 hpsv hop
            exact ⟨bp.1, hlenBp, rfl, hw⟩
          · simp [hlenBp] at hev

theorem lowerCoreOp_sound :
    ∀ (op : CoreOp) (sp : List WPort) (n : WNode),
      lowerCoreOp op sp = .ok n →
      ∀ (ins : List WVal) (vals : List (List WVal)) (svs : List WVal) (st : WExecState)
        (ovs : List WVal) (st1 : WExecState),
        sp.mapM (getWVal ins vals) = some svs →
        evalCoreOp op svs st = some (ovs, st1) →
        evalWNode n ins vals st true = some (ovs, st1)
  | .const64 c, [], n, hok, _, _, svs, st, ovs, st1, hpsv, hev => by
    simp only [lowerCoreOp, Except.ok.injEq] at hok; subst hok
    cases svs with
    | nil =>
      simp only [evalCoreOp, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩; rfl
    | cons _ _ => simp at hpsv
  | .bin bop, [a, b], n, hok, ins, vals, svs, st, ovs, st1, hpsv, hev => by
    simp only [lowerCoreOp, Except.ok.injEq] at hok; subst hok
    simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, Pure.pure] at hpsv
    cases ha : getWVal ins vals a <;> cases hb : getWVal ins vals b <;> simp [ha, hb] at hpsv
    subst hpsv
    simp only [evalCoreOp, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩; simp [evalWNode, ha, hb]
  | .cmp cop, [a, b], n, hok, ins, vals, svs, st, ovs, st1, hpsv, hev => by
    simp only [lowerCoreOp, Except.ok.injEq] at hok; subst hok
    simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, Pure.pure] at hpsv
    cases ha : getWVal ins vals a <;> cases hb : getWVal ins vals b <;> simp [ha, hb] at hpsv
    subst hpsv
    simp only [evalCoreOp, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩; simp [evalWNode, ha, hb]
  | .shift sop k, [a], n, hok, ins, vals, svs, st, ovs, st1, hpsv, hev => by
    simp only [lowerCoreOp, Except.ok.injEq] at hok; subst hok
    simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, Pure.pure] at hpsv
    cases ha : getWVal ins vals a <;> simp [ha] at hpsv
    subst hpsv
    simp only [evalCoreOp] at hev
    by_cases hk : k < 64
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩; simp [evalWNode, ha, hk]
    · simp [hk] at hev
  | .assertNz, [c], n, hok, ins, vals, svs, st, ovs, st1, hpsv, hev => by
    simp only [lowerCoreOp, Except.ok.injEq] at hok; subst hok
    simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, Pure.pure] at hpsv
    cases hc : getWVal ins vals c with
    | none => simp [hc] at hpsv
    | some vc =>
      simp only [hc, Option.some.injEq] at hpsv
      subst hpsv
      simp only [evalCoreOp] at hev
      by_cases h0 : (vc.asWord64 == 0#64) = true
      · simp [h0] at hev
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩; simp [evalWNode, hc, h0]
  | .ramLoad, [lv, av], n, hok, ins, vals, svs, st, ovs, st1, hpsv, hev => by
    simp only [lowerCoreOp, Except.ok.injEq] at hok; subst hok
    simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, Pure.pure] at hpsv
    cases hl : getWVal ins vals lv <;> cases ha : getWVal ins vals av <;> simp [hl, ha] at hpsv
    subst hpsv
    simp only [evalCoreOp, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩; simp [evalWNode, hl, ha]
  | .ramStore, [lv, av, vv], n, hok, ins, vals, svs, st, ovs, st1, hpsv, hev => by
    simp only [lowerCoreOp, Except.ok.injEq] at hok; subst hok
    simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, Pure.pure] at hpsv
    cases hl : getWVal ins vals lv <;> cases ha : getWVal ins vals av <;>
      cases hv : getWVal ins vals vv <;> simp [hl, ha, hv] at hpsv
    subst hpsv
    simp only [evalCoreOp, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩; simp [evalWNode, hl, ha, hv]
  | .shoutRead tid, [lv, iv], n, hok, ins, vals, svs, st, ovs, st1, hpsv, hev => by
    simp only [lowerCoreOp, Except.ok.injEq] at hok; subst hok
    simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, Pure.pure] at hpsv
    cases hl : getWVal ins vals lv <;> cases hi : getWVal ins vals iv <;> simp [hl, hi] at hpsv
    subst hpsv
    rename_i lval ival
    simp only [evalCoreOp] at hev
    by_cases hlive : (!lval.asBool) = true
    · simp only [hlive, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩; simp [evalWNode, hl, hi, hlive]
    · simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hev
      cases htbl : st.tables[tid]? with
      | none => simp [htbl] at hev
      | some tbl =>
        rw [htbl] at hev
        dsimp only at hev
        cases hv : tbl[ival.asWord64.toNat]? with
        | none => simp [hv] at hev
        | some v =>
          rw [hv] at hev
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl⟩
          simp [evalWNode, hl, hi, hlive, htbl, hv]
  | .ifElse tG eG, p :: args, n, hok, ins, vals, svs, st, ovs, st1, hpsv, hev => by
    unfold lowerCoreOp at hok
    cases ht : lowerCoreToWRegion tG with
    | error err => rw [ht] at hok; cases hok
    | ok wt =>
      rw [ht] at hok
      cases he : lowerCoreToWRegion eG with
      | error err => rw [he] at hok; cases hok
      | ok we =>
        rw [he] at hok; simp only [Except.ok.injEq] at hok; subst hok
        simp only [List.mapM_cons, bind, Option.bind, Pure.pure] at hpsv
        cases hp : getWVal ins vals p with
        | none => rw [hp] at hpsv; cases hpsv
        | some pv =>
          rw [hp] at hpsv
          cases ha : args.mapM (getWVal ins vals) with
          | none => rw [ha] at hpsv; cases hpsv
          | some argVs =>
            rw [ha] at hpsv; cases hpsv
            simp only [evalCoreOp] at hev
            by_cases hnz : (pv.asWord64 != 0#64) = true
            · simp only [hnz, ↓reduceIte] at hev
              have hw := lowerCatenaToWRegion_sound tG wt ht argVs st ovs st1 hev
              simp [evalWNode, hp, ha, hnz, hw]
            · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hev
              have hw := lowerCatenaToWRegion_sound eG we he argVs st ovs st1 hev
              simp [evalWNode, hp, ha, hnz, hw]
  | .foldStatic trip bG, args, n, hok, ins, vals, svs, st, ovs, st1, hpsv, hev => by
    unfold lowerCoreOp at hok
    cases hb : lowerCoreToWRegion bG with
    | error err => rw [hb] at hok; cases hok
    | ok wb =>
      rw [hb] at hok; simp only [Except.ok.injEq] at hok; subst hok
      simp only [evalCoreOp] at hev
      have hw := iterateW_congr (fun xs s => evalCoreGraph bG xs s)
        (fun xs s => wb.eval xs s true)
        (fun xs s ys s' h => lowerCatenaToWRegion_sound bG wb hb xs s ys s' h)
        trip svs st ovs st1 hev
      simp [evalWNode, hpsv, hw]
  | .const64 _, _ :: _, _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .bin _, [], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .bin _, [_], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .bin _, _ :: _ :: _ :: _, _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .cmp _, [], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .cmp _, [_], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .cmp _, _ :: _ :: _ :: _, _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .shift _ _, [], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .shift _ _, _ :: _ :: _, _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .assertNz, [], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .assertNz, _ :: _ :: _, _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .ramLoad, [], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .ramLoad, [_], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .ramLoad, _ :: _ :: _ :: _, _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .ramStore, [], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .ramStore, [_], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .ramStore, [_, _], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .ramStore, _ :: _ :: _ :: _ :: _, _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .shoutRead _, [], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .shoutRead _, [_], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .shoutRead _, _ :: _ :: _ :: _, _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
  | .ifElse _ _, [], _, hok, _, _, _, _, _, _, _, _ => by simp [lowerCoreOp] at hok
end

/-- The larger of two words, by a conditional. -/
def coreMaxGraph : CoreGraph :=
  .mk 2
    [ .mk (.cmp .ult) [0, 1] [2],
      .mk (.ifElse (.mk 2 [] [1]) (.mk 2 [] [0])) [2, 0, 1] [3] ]
    [3]

/-- Store a word and load it back. -/
def coreRamRoundtripGraph : CoreGraph :=
  .mk 2
    [ .mk (.const64 1#64) [] [2],
      .mk .ramStore [2, 0, 1] [],
      .mk .ramLoad [2, 0] [3] ]
    [3]

/-- Reads a node nothing drives. -/
def coreMalformedGraph : CoreGraph :=
  .mk 1 [.mk (.bin .add) [0, 99] [1]] [1]

theorem lowerCoreToWRegion_examples :
    (match lowerCoreToWRegion coreMaxGraph with
     | .ok wr =>
       (match wr.eval [.w64 (BitVec.allOnes 64), .w64 5#64] (WExecState.empty) with
        | some (outs, _) => outs == [.w64 (BitVec.allOnes 64)]
        | none => false) &&
       (match wr.eval [.w64 3#64, .w64 9#64] (WExecState.empty) with
        | some (outs, _) => outs == [.w64 9#64]
        | none => false)
     | .error _ => false) = true ∧
    (match lowerCoreToWRegion coreRamRoundtripGraph with
     | .ok wr =>
       (match wr.eval [.w64 16#64, .w64 0xDEADBEEFCAFEBABE#64] (WExecState.empty) with
        | some (outs, st') => outs == [.w64 0xDEADBEEFCAFEBABE#64] && st'.ramTrace.length == 2
        | none => false)
     | .error _ => false) = true ∧
    (match lowerCoreToWRegion coreMalformedGraph with
     | .ok _ => false
     | .error _ => true) = true := by
  decide +kernel

/-! ## Part II: upstream graphs -/

/-- Upstream `metacat::tree::Tree<(), Operation>`: an object type. `leaf i` is type variable `i`. -/
inductive CatenaObj where
  | empty
  | leaf (id : Nat)
  | node (op : String) (arity : Nat) (args : List CatenaObj)
  deriving BEq, Repr, Inhabited

/-- Upstream `OperationWithBoundarySizes<Operation>` + hypergraph adjacency. -/
structure CatenaEdge where
  op : String
  sourceSizes : List Nat
  targetSizes : List Nat
  sources : List Nat
  targets : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- One compiled `program` definition from `report.unpacked_products`. -/
structure CatenaTerm where
  name : String
  nodes : List CatenaObj
  edges : List CatenaEdge
  sources : List Nat
  targets : List Nat
  quotientEmpty : Bool
  deriving BEq, Repr, Inhabited

/-- Complete serialized `CatenaProgram`. -/
structure CatenaProg where
  defs : List (String × CatenaTerm)
  loweredEntries : List String
  deriving Repr

/-- Runtime types. -/
inductive Rt where
  | bool | u32 | u64 | f32 | bf16 | bf16x2
  | memOwn | memRef
  | global (size align : Nat)
  | grid | index | block | thread
  deriving DecidableEq, Repr

def Rt.wordCount : Rt → Nat
  | .bool | .u32 | .u64 | .f32 | .bf16 | .bf16x2 => 1
  | .memOwn | .memRef => 2
  | .global .. | .index => 3
  | .grid => 4
  | .block => 7
  | .thread => 10

def Rt.isNumeric : Rt → Bool
  | .u32 | .u64 | .f32 | .bf16 => true
  | _ => false

def Rt.isIntegral : Rt → Bool
  | .u32 | .u64 => true
  | _ => false

def Rt.elemLayout : Rt → Option (Nat × Nat)
  | .bool => some (1, 1)
  | .bf16 => some (2, 2)
  | .u32 | .f32 | .bf16x2 => some (4, 4)
  | .u64 => some (8, 8)
  | _ => none

/-- Errors, one constructor per `dsig_catena::CatenaError` variant that comes from here. -/
inductive CatenaErr where
  | definition (msg : String)
  | unsupported (op reason : String)
  | graph (msg : String)
  | trap (msg : String)
  deriving DecidableEq, Repr

def CatenaErr.encodeMsg : CatenaErr → String
  | .definition m => s!"DEF|{m}"
  | .unsupported op r => s!"UNSUPPORTED|{op}|{r}"
  | .graph m => s!"GRAPH|{m}"
  | .trap m => s!"TRAP|{m}"

abbrev CM (α : Type) := Except CatenaErr α

private def matchObjNode (o : CatenaObj) (name : String) : Option (List CatenaObj) :=
  match o with
  | .node op 0 args => if op == name then some args else none
  | _ => none

private def isUnitObj (o : CatenaObj) : Bool :=
  (matchObjNode o "1").isSome

private partial def flattenObject : CatenaObj → List CatenaObj
  | .empty => []
  | .node op _ [] => if op == "1" then [] else [.node op 0 []]
  | .node op ar args =>
    if op == "*" then args.flatMap flattenObject
    else [.node op ar args]
  | o => [o]

private def concreteTy (ty : CatenaObj) : CM Rt := do
  match ty with
  | .node op 0 args =>
    match op, args with
    | "bool", [] => .ok .bool
    | "u32", [] => .ok .u32
    | "u64", [] => .ok .u64
    | "f32", [] => .ok .f32
    | "bf16", [] => .ok .bf16
    | "bf16x2", [] => .ok .bf16x2
    | "mem", [cap] =>
      if matchObjNode cap "cap.own" == some [] then .ok .memOwn
      else if matchObjNode cap "cap.ref" == some [] then .ok .memRef
      else .error (.unsupported (reprStr ty) "runtime type outside the lowered fragment")
    | "stdlib.gpu.memory.type.Ix", [_] => .ok .u64
    | "stdlib.gpu.memory.type.SlotName", [_] => .ok .u64
    | "stdlib.gpu.memory.type.Global", [_, elem] => do
      let ert ← concreteTy elem
      match ert.elemLayout with
      | some (sz, al) => .ok (.global sz al)
      | none => .error (.unsupported (reprStr ty) "unsupported global element type")
    | "stdlib.gpu.geometry.type.Grid", [_, _] => .ok .grid
    | "stdlib.gpu.geometry.type.Block", [_, _, _] => .ok .block
    | "stdlib.gpu.geometry.type.Thread", [_, _, _, _] => .ok .thread
    | "stdlib.gpu.geometry.type.Index", [_] => .ok .index
    | _, _ => .error (.unsupported (reprStr ty) "runtime type outside the lowered fragment")
  | _ => .error (.unsupported (reprStr ty) "abstract type has no runtime representation")

private def runtimeTy (ty : CatenaObj) : CM (Option Rt) :=
  match matchObjNode ty "val" with
  | some [inner] => (concreteTy inner).map some
  | _ =>
    match matchObjNode ty ":" with
    | some [_, inner] => (concreteTy inner).map some
    | _ =>
      if (matchObjNode ty "*").isSome then
        .error (.unsupported "*" "a product reached lowering unflattened")
      else .ok none

inductive NodeKind where
  | erased
  | rt (r : Rt)
  | func
  deriving DecidableEq, Repr

private def nodeKind (ty : CatenaObj) : CM NodeKind := do
  let inner := match matchObjNode ty "val" with | some [i] => i | _ => ty
  if (matchObjNode inner "->").isSome then return .func
  match ← runtimeTy ty with
  | some r => .ok (.rt r)
  | none => .ok .erased

private def functionParts (ty : CatenaObj) : Option (CatenaObj × CatenaObj) :=
  let inner := match matchObjNode ty "val" with | some [i] => i | _ => ty
  match matchObjNode inner "->" with
  | some [d, c] => some (d, c)
  | _ => none

private def sourcePrimitive : String → String
  | "core.ifc" => "core.if"
  | "core.if_guardedc" => "core.if_guarded"
  | "core.fold.boundedc" => "core.fold.bounded"
  | "core.fold.tracec" => "core.fold.trace"
  | "core.fold.bounded_u64c" => "core.fold.bounded_u64"
  | "core.fold.trace_u64c" => "core.fold.trace_u64"
  | "unsafe.launchc" => "unsafe.launch"
  | "unsafe.launch_sharedc" => "unsafe.launch_shared"
  | s => s

inductive CatPrim where
  | add | sub | mul | div | rem | ceilDivU64
  | bitAnd | bitOr | bitXor
  | lsl (k : Nat) | lsr (k : Nat) | asr (k : Nat)
  | less | lessEqual | greater | greaterEqual | equal | notEqual | min | max
  | and | or
  | u32Add | u32Sub | u32Mul | u32Div | u32Rem | u32CeilDiv | u32ShiftRight
  | u64ToU32 | u32ToF32 | f32RoundToU32
  | f32Add | f32Sub | f32Mul | f32Div | f32Neg
  | f32Less | f32LessEqual | f32Greater | f32GreaterEqual | f32Equal | f32NotEqual | f32Min | f32Max
  | bf16Add | bf16Sub | bf16Mul | bf16Div | bf16Neg
  | bf16Less | bf16LessEqual | bf16Greater | bf16GreaterEqual | bf16Equal | bf16NotEqual | bf16Min | bf16Max
  | bf16ToF32 | f32ToBf16 | bf16x2Pack | bf16x2Low | bf16x2High
  deriving DecidableEq, Repr

private def CatPrim.fromNumeric (name : String) (ty : Rt) : Option CatPrim :=
  match ty, name with
  | .u64, "+" => some .add | .u64, "-" => some .sub | .u64, "*" => some .mul
  | .u64, "/" => some .div | .u64, "escaped.25" => some .rem
  | .u64, "ceil_div" | .u64, "ceil_div_u64" => some .ceilDivU64
  | .u64, "less" => some .less | .u64, "less_equal" => some .lessEqual
  | .u64, "greater" => some .greater | .u64, "greater_equal" => some .greaterEqual
  | .u64, "equal" => some .equal | .u64, "not_equal" => some .notEqual
  | .u64, "min" => some .min | .u64, "max" => some .max
  | .u32, "+" => some .u32Add | .u32, "-" => some .u32Sub | .u32, "*" => some .u32Mul
  | .u32, "/" => some .u32Div | .u32, "escaped.25" => some .u32Rem
  | .u32, "ceil_div" | .u32, "ceil_div_u32" => some .u32CeilDiv
  | .u32, "less" => some .less | .u32, "less_equal" => some .lessEqual
  | .u32, "greater" => some .greater | .u32, "greater_equal" => some .greaterEqual
  | .u32, "equal" => some .equal | .u32, "not_equal" => some .notEqual
  | .u32, "min" => some .min | .u32, "max" => some .max
  | .f32, "+" => some .f32Add | .f32, "-" => some .f32Sub | .f32, "*" => some .f32Mul
  | .f32, "/" => some .f32Div
  | .f32, "less" => some .f32Less | .f32, "less_equal" => some .f32LessEqual
  | .f32, "greater" => some .f32Greater | .f32, "greater_equal" => some .f32GreaterEqual
  | .f32, "equal" => some .f32Equal | .f32, "not_equal" => some .f32NotEqual
  | .f32, "min" => some .f32Min | .f32, "max" => some .f32Max
  | .bf16, "+" => some .bf16Add | .bf16, "-" => some .bf16Sub | .bf16, "*" => some .bf16Mul
  | .bf16, "/" => some .bf16Div
  | .bf16, "less" => some .bf16Less | .bf16, "less_equal" => some .bf16LessEqual
  | .bf16, "greater" => some .bf16Greater | .bf16, "greater_equal" => some .bf16GreaterEqual
  | .bf16, "equal" => some .bf16Equal | .bf16, "not_equal" => some .bf16NotEqual
  | .bf16, "min" => some .bf16Min | .bf16, "max" => some .bf16Max
  | _, _ => none

private def CatPrim.resultFor (p : CatPrim) (op : Rt) : Rt :=
  match p with
  | .less | .lessEqual | .greater | .greaterEqual | .equal | .notEqual | .and | .or
  | .f32Less | .f32LessEqual | .f32Greater | .f32GreaterEqual | .f32Equal | .f32NotEqual
  | .bf16Less | .bf16LessEqual | .bf16Greater | .bf16GreaterEqual | .bf16Equal | .bf16NotEqual => .bool
  | .u64ToU32 | .f32RoundToU32 | .u32ShiftRight => .u32
  | .u32ToF32 | .bf16ToF32 => .f32
  | .f32ToBf16 | .bf16x2Low | .bf16x2High => .bf16
  | .bf16x2Pack => .bf16x2
  | _ => op

/-- The value of an integer operation on known operands; `none` when it would trap. -/
private def foldConst (p : CatPrim) (x y : UInt64) : Option UInt64 :=
  match p with
  | .add => some (x + y)
  | .sub => some (x - y)
  | .mul => some (x * y)
  | .div => if y == 0 then none else some (x / y)
  | .rem => if y == 0 then none else some (x % y)
  | .ceilDivU64 => if y == 0 then none else some ((x / y) + (if x % y != 0 then 1 else 0))
  | .bitAnd => some (x &&& y)
  | .bitOr => some (x ||| y)
  | .bitXor => some (x ^^^ y)
  | .lsl k => if k < 64 then some (x <<< k.toUInt64) else none
  | .lsr k => if k < 64 then some (x >>> k.toUInt64) else none
  | .asr k => if k < 64 then some (BitVec.sshiftRight x.toBitVec k).toNat.toUInt64 else none
  | .less => some (if x < y then 1 else 0)
  | .lessEqual => some (if x ≤ y then 1 else 0)
  | .greater => some (if y < x then 1 else 0)
  | .greaterEqual => some (if y ≤ x then 1 else 0)
  | .equal => some (if x == y then 1 else 0)
  | .notEqual => some (if x != y then 1 else 0)
  | .min => some (if x < y then x else y)
  | .max => some (if y < x then x else y)
  | .and => some (if x != 0 && y != 0 then 1 else 0)
  | .or => some (if x != 0 || y != 0 then 1 else 0)
  | .u32Add => some (x.toUInt32 + y.toUInt32).toUInt64
  | .u32Sub => some (x.toUInt32 - y.toUInt32).toUInt64
  | .u32Mul => some (x.toUInt32 * y.toUInt32).toUInt64
  | .u32Div => let b := y.toUInt32; if b == 0 then none else some (x.toUInt32 / b).toUInt64
  | .u32Rem => let b := y.toUInt32; if b == 0 then none else some (x.toUInt32 % b).toUInt64
  | .u32CeilDiv =>
    let a := x.toUInt32; let b := y.toUInt32
    if b == 0 then none else some ((a / b) + (if a % b != 0 then 1 else 0)).toUInt64
  | .u32ShiftRight => if y < 32 then some (x.toUInt32 >>> y.toUInt32).toUInt64 else none
  | .u64ToU32 => if x ≤ 0xFFFFFFFF then some x else none
  | _ => none

inductive StructOp where
  | memCast (size align : Nat)
  | globalFromMem (size align : Nat)
  | globalToMem
  | globalCastEqual
  | globalSize
  | makeGrid | blockIndex | inBlockIndex | inGridIndex
  | indexCoord (k : Nat)
  | rowMajor
  deriving DecidableEq, Repr

/-- What a graph node holds while the graph is walked: nothing, the words of a runtime value, or a
statically known function. -/
inductive Slot (V : Type) where
  | erased
  | val (r : Rt) (ws : List V)
  | func (name : String)
  deriving Repr

def Slot.rt {V : Type} : Slot V → Option Rt
  | .val r _ => some r
  | _ => none

def Slot.kind {V : Type} : Slot V → NodeKind
  | .erased => .erased
  | .val r _ => .rt r
  | .func _ => .func

def Slot.single {V : Type} : Slot V → Option V
  | .val _ [v] => some v
  | _ => none

def Slot.runtime {V : Type} : Slot V → Option (Rt × List V)
  | .val r ws => some (r, ws)
  | _ => none

inductive OpClass where
  | call
  | eval
  | fnRef (name : String)
  | ifElse (guarded : Bool)
  | fold (isU64 hasTrace : Bool)
  | constVal (r : Rt) (bits : UInt64)
  | erased
  | assertNz (idx : Nat)
  | forward (idx : Option Nat)
  | retype (idx : Nat) (r : Rt)
  | prefix_ (idxs : List Nat)
  | unary (p : CatPrim) (x : Nat) (r : Rt)
  | prim (p : CatPrim) (x y : Nat) (r : Rt)
  | structOp (s : StructOp)
  | globalRead
  | globalWrite
  | launch

private def parseHexNat (s : String) : Option UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for c in s.toList do
    let d : Option UInt64 :=
      if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt64
      else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat).toUInt64
      else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat).toUInt64
      else none
    match d with
    | some v => acc := (acc <<< 4) ||| v
    | none => return none
  return some acc

private def splitOnce (s sep : String) : Option (String × String) :=
  match s.splitOn sep with
  | a :: b :: rest => some (a, sep.intercalate (b :: rest))
  | _ => none

private def stripPrefix? (s pfx : String) : Option String :=
  if s.startsWith pfx then some (s.drop pfx.length).toString else none

private def singleRtOut (op : String) (outTys : List NodeKind) : CM Rt := do
  let mut found : Option Rt := none
  for k in outTys do
    match k with
    | .rt r =>
      if found.isSome then throw (.unsupported op "expected one runtime result")
      found := some r
    | .erased => pure ()
    | .func => throw (.unsupported op "function-valued primitive result")
  match found with
  | some r => pure r
  | none => throw (.unsupported op "expected one runtime result")

private def isErasedEvidenceOp : String → Bool
  | "numeric.u32_subtype_u64"
  | "stdlib.numeric.integral.int" | "stdlib.numeric.integral.u32" | "stdlib.numeric.integral.u64"
  | "stdlib.numeric.numeric.int" | "stdlib.numeric.numeric.u32" | "stdlib.numeric.numeric.u64"
  | "stdlib.numeric.numeric.f32" | "stdlib.numeric.numeric.bf16"
  | "stdlib.numeric.signed.int" | "stdlib.numeric.signed.f32" | "stdlib.numeric.signed.bf16"
  | "stdlib.numeric.floating.f32" | "stdlib.numeric.floating.bf16"
  | "stdlib.gpu.memory.memoryelement.u32" | "stdlib.gpu.memory.memoryelement.u64"
  | "stdlib.gpu.memory.memoryelement.f32" | "stdlib.gpu.memory.memoryelement.bf16"
  | "stdlib.gpu.memory.memoryelement.bf16x2" => true
  | _ => false

private def classifyOp {V : Type} (defsMap : Std.HashMap String CatenaTerm)
    (allowRamDeref : Bool) (opRaw : String) (ins : List (Slot V))
    (inObjs : List CatenaObj) (outTys : List NodeKind) (outObjs : List CatenaObj) : CM OpClass := do
  if defsMap.contains opRaw then return .call
  let op := sourcePrimitive opRaw
  let allOutErased : CM Unit :=
    if outTys.all (· == .erased) then .ok ()
    else .error (.unsupported op "an erased operation has a runtime result")
  if let some rest := (stripPrefix? op "type.const.").orElse (fun _ => stripPrefix? op "const.") then
    let some (kind, hex) := splitOnce rest ".0x" | throw (.unsupported op "invalid integer constant")
    let (width, rt) ← match kind with
      | "u32" => pure (8, Rt.u32)
      | "u64" => pure (16, Rt.u64)
      | _ => throw (.unsupported op "integer constant outside u32/u64")
    if !ins.isEmpty || (← singleRtOut op outTys) != rt then
      throw (.unsupported op "constant type or arity mismatch")
    if hex.length != width then throw (.unsupported op "invalid integer constant width")
    let some c := parseHexNat hex | throw (.unsupported op "invalid integer constant width")
    return .constVal rt c
  if isErasedEvidenceOp op then
    allOutErased
    return .erased
  if op.startsWith "meta." then
    let flat := (List.range ins.length).filter fun i => !(isUnitObj (inObjs.getD i .empty))
    let pfx := Id.run do
      let mut cnt := 0
      for (i, b) in flat.zip outObjs do
        if inObjs.getD i .empty == b then cnt := cnt + 1 else break
      pure cnt
    if (flat.drop pfx).any fun i => (ins[i]?.map Slot.kind) != some .erased then
      throw (.unsupported op "meta projection drops a runtime operand")
    if (outTys.drop pfx).any (· != .erased) then
      throw (.unsupported op "meta projection adds a runtime result")
    return .prefix_ (flat.take pfx)
  match op with
  | "eval" => return .eval
  | "smolcat.callback.symbol" =>
    if ins.any (fun s => s.kind != .erased) then throw (.unsupported op "callback symbol requires erased inputs")
    allOutErased
    return .erased
  | "smolcat.value.named" =>
    let flat := (List.range ins.length).filter fun i => !(isUnitObj (inObjs.getD i .empty))
    match flat with
    | [vIdx] =>
      if outTys.length != 1 || (ins[vIdx]?.map Slot.kind) != outTys[0]? then
        throw (.unsupported op "named must preserve the runtime value")
      return .forward (some vIdx)
    | _ => throw (.unsupported op "named takes one operand")
  | "smolcat.value.named_at" =>
    let flat := (List.range ins.length).filter fun i => !(isUnitObj (inObjs.getD i .empty))
    match flat with
    | [vIdx, wIdx] =>
      if (ins[wIdx]?.map Slot.kind) != some .erased || outTys.length != 1 ||
          (ins[vIdx]?.map Slot.kind) != outTys[0]? then
        throw (.unsupported op "named_at must preserve the runtime value")
      return .forward (some vIdx)
    | _ => throw (.unsupported op "named_at takes a value and a witness")
  | ":.forget" | ":.ty" =>
    match ins with
    | [value] =>
      if outTys.isEmpty || some value.kind != outTys[0]? then
        throw (.unsupported op "must preserve the runtime value")
      if (outTys.drop 1).any (· != .erased) then
        throw (.unsupported op "extra results must be erased")
      return .forward (some 0)
    | _ => throw (.unsupported op "expected one operand")
  | ":.param" =>
    if ins.length != 1 then throw (.unsupported op "expected one operand")
    allOutErased
    return .forward none
  | "unsafe.discard" =>
    match ins, inObjs with
    | [proof], [ty] =>
      if proof.kind != .erased || (match matchObjNode ty "|-" with | some [_] => false | _ => true) then
        throw (.unsupported op "discard requires a proof")
      if !outObjs.all isUnitObj then throw (.unsupported op "discard can only return unit")
      return .erased
    | _, _ => throw (.unsupported op "discard requires one proof")
  | "unsafe.assume" =>
    if inObjs.any (fun t => !isUnitObj t) then throw (.unsupported op "assume requires unit")
    match outObjs with
    | [ty] =>
      if (match matchObjNode ty "|-" with | some [_] => false | _ => true) then
        throw (.unsupported op "assume must return one proof")
      allOutErased
      return .erased
    | _ => throw (.unsupported op "assume must return one proof")
  | "ax-mp" | "stdlib.assert.ax_mp" | "core.and_intro" | "core.and_elim" | "core.truth" =>
    if ins.any (fun s => s.kind != .erased) then throw (.unsupported op "logical rule requires erased operands")
    allOutErased
    return .erased
  | "stdlib.assert.assert_true" =>
    let rts := (ins.zipIdx).filterMap fun (s, i) => if s.rt.isSome then some i else none
    match rts with
    | [cond] =>
      if (ins[cond]?.bind Slot.rt) != some .bool then throw (.unsupported op "assert_true condition must be bool")
      allOutErased
      return .assertNz cond
    | _ => throw (.unsupported op "assert_true requires one condition")
  | "unsafe.launch" =>
    if allowRamDeref then return .launch
    else throw (.unsupported op "a launch only acts through memory, which this lowering has none of")
  | "core.if" => return .ifElse false
  | "core.if_guarded" => return .ifElse true
  | "core.fold.bounded" => return .fold false false
  | "core.fold.trace" => return .fold false true
  | "core.fold.bounded_u64" => return .fold true false
  | "core.fold.trace_u64" => return .fold true true
  | _ => pure ()
  if let some defName := stripPrefix? op "name." then
    if ins.any (fun s => s.kind != .erased) || outTys != [.func] then
      throw (.unsupported op s!"a function reference has one function result and no runtime operands, not {ins.length} -> {reprStr outTys}")
    return .fnRef defName
  if op == "bool.t" || op == "bool.f" then
    let c : UInt64 := if op == "bool.t" then 1 else 0
    if ins.any (fun s => s.kind != .erased) || (← singleRtOut op outTys) != .bool then
      throw (.unsupported op "boolean constant must be () -> bool")
    return .constVal .bool c
  if ins.any (fun s => s.kind == .func) then
    throw (.unsupported op "unexpected function reference operand")
  let rtIdx := (ins.zipIdx).filterMap fun (s, i) => if s.rt.isSome then some i else none
  if let some mname := stripPrefix? op "stdlib.gpu.memory." then
    match mname with
    | "mem_cast_own_f32" | "mem_cast_ref_f32" => return .structOp (.memCast 4 4)
    | "mem_cast_own_u64" | "mem_cast_ref_u64" => return .structOp (.memCast 8 8)
    | "mem_cast_own_bf16" | "mem_cast_ref_bf16" => return .structOp (.memCast 2 2)
    | "mem_cast_own_bf16x2" | "mem_cast_ref_bf16x2" => return .structOp (.memCast 4 4)
    | "global_own_u32" | "global_ref_u32" | "global_own_f32" | "global_ref_f32"
    | "global_own_bf16x2" | "global_ref_bf16x2" => return .structOp (.globalFromMem 4 4)
    | "global_own_u64" | "global_ref_u64" => return .structOp (.globalFromMem 8 8)
    | "global_own_bf16" | "global_ref_bf16" => return .structOp (.globalFromMem 2 2)
    | "global_u32_to_mem" | "global_u64_to_mem" | "global_f32_to_mem"
    | "global_bf16_to_mem" | "global_bf16x2_to_mem" => return .structOp .globalToMem
    | "global_cast_equal_own" | "global_cast_equal_ref" => return .structOp .globalCastEqual
    | "size" => return .structOp .globalSize
    | "ix" | "slot_name" =>
      match rtIdx with
      | [x] =>
        if (ins[x]?.bind Slot.rt) != some .u64 || (← singleRtOut op outTys) != .u64 then
          throw (.unsupported op "ix/slot_name must be u64 -> u64")
        return .retype x .u64
      | _ => throw (.unsupported op "ix/slot_name requires one u64 operand")
    | "global_read" | "global_read_unsafe" =>
      if allowRamDeref then return .globalRead
      else throw (.unsupported op "memory operation outside the pure descriptor fragment")
    | "global_write" =>
      if allowRamDeref then return .globalWrite
      else throw (.unsupported op "memory operation outside the pure descriptor fragment")
    | _ => throw (.unsupported op "memory operation outside the pure descriptor fragment")
  if let some gname := stripPrefix? op "stdlib.gpu.geometry." then
    match gname with
    | "make_grid" => return .structOp .makeGrid
    | "block_index" => return .structOp .blockIndex
    | "in_block_index" => return .structOp .inBlockIndex
    | "in_grid_index" => return .structOp .inGridIndex
    | "x" => return .structOp (.indexCoord 0)
    | "y" => return .structOp (.indexCoord 1)
    | "z" => return .structOp (.indexCoord 2)
    | "row_major" => return .structOp .rowMajor
    | _ => throw (.unsupported op "unsupported geometry operation")
  match op with
  | "u32.bitcast-f32" | "stdlib.math.from_bits" =>
    match rtIdx with
    | [x] =>
      if (ins[x]?.bind Slot.rt) != some .u32 || (← singleRtOut op outTys) != .f32 then
        throw (.unsupported op "expected u32 -> f32")
      return .retype x .f32
    | _ => throw (.unsupported op "expected one u32 operand")
  | "stdlib.math.f32_bits" =>
    match rtIdx with
    | [x] =>
      if (ins[x]?.bind Slot.rt) != some .f32 || (← singleRtOut op outTys) != .u32 then
        throw (.unsupported op "expected f32 -> u32")
      return .retype x .u32
    | _ => throw (.unsupported op "expected one f32 operand")
  | "stdlib.math.round_to_u32" =>
    match rtIdx with
    | [x] =>
      if (ins[x]?.bind Slot.rt) != some .f32 || (← singleRtOut op outTys) != .u32 then
        throw (.unsupported op "expected f32 -> u32")
      return .unary .f32RoundToU32 x .u32
    | _ => throw (.unsupported op "expected one f32 operand")
  | "stdlib.math.shift_right" =>
    match rtIdx with
    | [x, y] =>
      if (ins[x]?.bind Slot.rt) != some .u32 || (ins[y]?.bind Slot.rt) != some .u32 ||
          (← singleRtOut op outTys) != .u32 then
        throw (.unsupported op "expected (u32, u32) -> u32")
      return .prim .u32ShiftRight x y .u32
    | _ => throw (.unsupported op "expected two u32 operands")
  | "bf16.to-f32" =>
    match rtIdx with
    | [x] =>
      if (ins[x]?.bind Slot.rt) != some .bf16 || (← singleRtOut op outTys) != .f32 then
        throw (.unsupported op "expected bf16 -> f32")
      return .unary .bf16ToF32 x .f32
    | _ => throw (.unsupported op "expected one bf16 operand")
  | "f32.to-bf16" =>
    match rtIdx with
    | [x] =>
      if (ins[x]?.bind Slot.rt) != some .f32 || (← singleRtOut op outTys) != .bf16 then
        throw (.unsupported op "expected f32 -> bf16")
      return .unary .f32ToBf16 x .bf16
    | _ => throw (.unsupported op "expected one f32 operand")
  | "bf16x2.pack" =>
    match rtIdx with
    | [x, y] =>
      if (ins[x]?.bind Slot.rt) != some .bf16 || (ins[y]?.bind Slot.rt) != some .bf16 ||
          (← singleRtOut op outTys) != .bf16x2 then
        throw (.unsupported op "expected (bf16, bf16) -> bf16x2")
      return .prim .bf16x2Pack x y .bf16x2
    | _ => throw (.unsupported op "expected two bf16 operands")
  | "bf16x2.low" =>
    match rtIdx with
    | [x] =>
      if (ins[x]?.bind Slot.rt) != some .bf16x2 || (← singleRtOut op outTys) != .bf16 then
        throw (.unsupported op "expected bf16x2 -> bf16")
      return .unary .bf16x2Low x .bf16
    | _ => throw (.unsupported op "expected one bf16x2 operand")
  | "bf16x2.high" =>
    match rtIdx with
    | [x] =>
      if (ins[x]?.bind Slot.rt) != some .bf16x2 || (← singleRtOut op outTys) != .bf16 then
        throw (.unsupported op "expected bf16x2 -> bf16")
      return .unary .bf16x2High x .bf16
    | _ => throw (.unsupported op "expected one bf16x2 operand")
  | "bool.and" | "bool.or" =>
    match rtIdx with
    | [x, y] =>
      if (ins[x]?.bind Slot.rt) != some .bool || (ins[y]?.bind Slot.rt) != some .bool ||
          (← singleRtOut op outTys) != .bool then
        throw (.unsupported op "boolean operand or result type mismatch")
      return .prim (if op == "bool.and" then .and else .or) x y .bool
    | _ => throw (.unsupported op "expected two bool operands")
  | _ => pure ()
  if let some name := stripPrefix? op "stdlib.numeric." then
    let outRt ← singleRtOut op outTys
    match name, rtIdx with
    | "zero", [] =>
      if outRt.isNumeric then return .constVal outRt 0
      else throw (.unsupported op "numeric operation outside the lowered fragment")
    | "numeric_size", [] =>
      if outRt != .u32 then throw (.unsupported op "numeric operation outside the lowered fragment")
      let elemOpt := inObjs.findSome? fun t =>
        (matchObjNode t "|-").bind fun ps =>
          ps.head?.bind fun p =>
            (matchObjNode p "stdlib.numeric.prop.Numeric").bind fun es => es.head?
      let some elemObj := elemOpt | throw (.unsupported op "missing Numeric evidence")
      let ert ← concreteTy elemObj
      let some (sz, _) := ert.elemLayout | throw (.unsupported op "unsupported numeric_size type")
      return .constVal .u32 sz.toUInt64
    | "coerce", [x] =>
      if (ins[x]?.bind Slot.rt) == some .u32 && outRt == .u64 then return .retype x .u64
      else throw (.unsupported op "numeric operation outside the lowered fragment")
    | "u64_to_u32", [x] =>
      if (ins[x]?.bind Slot.rt) == some .u64 && outRt == .u32 then return .unary .u64ToU32 x .u32
      else throw (.unsupported op "numeric operation outside the lowered fragment")
    | "u32_to_f32", [x] =>
      if (ins[x]?.bind Slot.rt) == some .u32 && outRt == .f32 then return .unary .u32ToF32 x .f32
      else throw (.unsupported op "numeric operation outside the lowered fragment")
    | "negate", [x] =>
      if (ins[x]?.bind Slot.rt) == some .f32 && outRt == .f32 then return .unary .f32Neg x .f32
      else if (ins[x]?.bind Slot.rt) == some .bf16 && outRt == .bf16 then return .unary .bf16Neg x .bf16
      else throw (.unsupported op "numeric operation outside the lowered fragment")
    | bname, [x, y] =>
      let some lhs := (ins[x]?.bind Slot.rt) | throw (.unsupported op "expected numeric operand")
      if !lhs.isNumeric || (ins[y]?.bind Slot.rt) != some lhs then
        throw (.unsupported op "numeric operand type mismatch")
      if (bname == "escaped.25" || bname == "ceil_div" || bname == "ceil_div_u32" || bname == "ceil_div_u64") &&
          !lhs.isIntegral then
        throw (.unsupported op "requires integral operands")
      let some p := CatPrim.fromNumeric bname lhs
        | throw (.unsupported op "numeric operation outside the lowered fragment")
      let resRt := p.resultFor lhs
      if outRt != resRt then throw (.unsupported op "result type does not match the operation")
      return .prim p x y resRt
    | _, _ => throw (.unsupported op "numeric operation outside the lowered fragment")
  throw (.unsupported op "operation outside the lowered fragment")

/-! ### Building a `WRegion`, and `f32`/`bf16` arithmetic in word operations

Fields that do not overlap are joined with `add`, not `or`: in the circuit an addition has no witness
and an `or` has one per bit of each operand. -/

private structure WBuilder where
  nodes : Array WNode := #[]
  /-- For each node, the value of its output 0 where it is known while lowering. -/
  consts : Array (Option UInt64) := #[]
  deriving Inhabited

private abbrev WBM (α : Type) := StateT WBuilder (Except CatenaErr) α

private def wbPush (n : WNode) (outs : Nat := 1) (c : Option UInt64 := none) : WBM (List WPort) := do
  let b ← get
  let idx := b.nodes.size
  set { b with nodes := b.nodes.push n, consts := b.consts.push c }
  pure ((List.range outs).map fun k => WPort.out idx k)

private def wbPush1 (n : WNode) (c : Option UInt64 := none) : WBM WPort := do
  let ps ← wbPush n 1 c
  pure (ps.headD (.inp 0))

private def wbKnown (p : WPort) : WBM (Option UInt64) := do
  match p with
  | .out n 0 => pure (((← get).consts[n]?).join)
  | _ => pure none

/-- Record that port `p` holds `c`. -/
private def wbLearn (p : WPort) (c : UInt64) : WBM Unit := do
  if let .out n 0 := p then modify fun b => { b with consts := b.consts.setIfInBounds n (some c) }

private def wbConst (c : UInt64) : WBM WPort := wbPush1 (.const64 c.toBitVec) (some c)
private def wbBin (op : WBinOp) (a b : WPort) : WBM WPort := wbPush1 (.binOp op a b)
private def wbCmp (op : WCmpOp) (a b : WPort) : WBM WPort := wbPush1 (.cmpOp op a b)
private def wbShift (op : WShiftOp) (a : WPort) (k : Nat) : WBM WPort := wbPush1 (.shiftConst op a k)

/-- How a nested region sees the ports `args` of the region around it: a constant is written again
inside, a repeated port is passed once. `passed` are the ports to pass, and `view` rebuilds `args`
inside from its first `passed.length` inputs. -/
private structure Crossing where
  passed : List WPort
  view : WBM (List WPort)

private def wbCross (args : List WPort) : WBM Crossing := do
  let mut passed : Array WPort := #[]
  let mut how : Array (UInt64 ⊕ Nat) := #[]
  for a in args do
    match ← wbKnown a with
    | some c => how := how.push (.inl c)
    | none =>
      match passed.findIdx? (· == a) with
      | some i => how := how.push (.inr i)
      | none =>
        how := how.push (.inr passed.size)
        passed := passed.push a
  pure ⟨passed.toList, how.toList.mapM fun
    | .inl c => wbConst c
    | .inr i => pure (.inp i)⟩

private def wbRegion (nIn : Nat) (body : WBM (List WPort)) : WBM (WRegion × Nat) := do
  let (outs, b) ← body.run {}
  pure (.mk (List.replicate nIn .word64) b.nodes.toList outs, outs.length)

private def wbGamma (pred : WPort) (args : List WPort)
    (buildYes : List WPort → WBM (List WPort))
    (buildNo : List WPort → WBM (List WPort)) : WBM (List WPort) := do
  match ← wbKnown pred with
  | some c => if c != 0 then buildYes args else buildNo args
  | none =>
    let x ← wbCross args
    let (tReg, nY) ← wbRegion x.passed.length do buildYes (← x.view)
    let (eReg, nN) ← wbRegion x.passed.length do buildNo (← x.view)
    if nY != nN then throw (.graph "conditional arms differ in result count")
    wbPush (.gamma pred x.passed tReg eReg) nY

private def MAX_THETA_TRIP : Nat := 4096

/-- `body fixed i state` for `i = 0, .., trip - 1`, where `fixed` does not change. -/
private def wbLoop (trip : Nat) (fixed state : List WPort)
    (body : List WPort → WPort → List WPort → WBM (List WPort)) : WBM (List WPort) := do
  if trip == 0 then return state
  let zero ← wbConst 0
  if trip == 1 then return ← body fixed zero state
  if trip > MAX_THETA_TRIP then
    throw (.unsupported "core.fold" "static fold trip count exceeds Theta unroll limit")
  let x ← wbCross fixed
  let nF := x.passed.length
  let nS := state.length
  let (reg, nOut) ← wbRegion (nF + 1 + nS) do
    let next ← body (← x.view) (.inp nF) ((List.range nS).map fun k => .inp (nF + 1 + k))
    let i' ← wbBin .add (.inp nF) (← wbConst 1)
    pure ((List.range nF).map WPort.inp ++ i' :: next)
  if nOut != nF + 1 + nS then throw (.graph "loop body results differ from its state")
  let outs ← wbPush (.theta trip (x.passed ++ zero :: state) reg) nOut
  pure (outs.drop (nF + 1))

private def wbSelect (cond yes no : WPort) : WBM WPort := do
  let ps ← wbGamma cond [yes, no] (fun a => pure [a.getD 0 (.inp 0)]) (fun a => pure [a.getD 1 (.inp 0)])
  pure (ps.headD (.inp 0))

private def wbSelect2 (cond : WPort) (yes no : WPort × WPort) : WBM (WPort × WPort) := do
  let ps ← wbGamma cond [yes.1, yes.2, no.1, no.2]
    (fun a => pure [a.getD 0 (.inp 0), a.getD 1 (.inp 0)])
    (fun a => pure [a.getD 2 (.inp 0), a.getD 3 (.inp 0)])
  pure (ps.getD 0 (.inp 0), ps.getD 1 (.inp 0))

private def wbIte1 (cond : WPort) (args : List WPort)
    (yes : List WPort → WBM WPort) (no : List WPort → WBM WPort) : WBM WPort := do
  let ps ← wbGamma cond args (fun a => do pure [← yes a]) (fun a => do pure [← no a])
  pure (ps.headD (.inp 0))

private def wbIte2 (cond : WPort) (args : List WPort)
    (yes : List WPort → WBM (WPort × WPort)) (no : List WPort → WBM (WPort × WPort)) :
    WBM (WPort × WPort) := do
  let ps ← wbGamma cond args
    (fun a => do let (v0, v1) ← yes a; pure [v0, v1])
    (fun a => do let (v0, v1) ← no a; pure [v0, v1])
  pure (ps.getD 0 (.inp 0), ps.getD 1 (.inp 0))

/-- Stop when `cond` is zero. -/
private def wbAssertNz (cond : WPort) : WBM Unit := do
  match ← wbKnown cond with
  | some c => if c == 0 then discard <| wbPush (.assertNz cond) 0
  | none => discard <| wbPush (.assertNz cond) 0

private def wbBandK (x : WPort) (m : UInt64) : WBM WPort := do wbBin .and x (← wbConst m)
private def wbBxorK (x : WPort) (m : UInt64) : WBM WPort := do wbBin .xor x (← wbConst m)
private def wbAddK (x : WPort) (c : UInt64) : WBM WPort := do wbBin .add x (← wbConst c)
private def wbSubK (x : WPort) (c : UInt64) : WBM WPort := do wbBin .sub x (← wbConst c)
private def wbKSub (c : UInt64) (x : WPort) : WBM WPort := do wbBin .sub (← wbConst c) x
private def wbEqK (x : WPort) (c : UInt64) : WBM WPort := do wbCmp .eq x (← wbConst c)
private def wbNeK (x : WPort) (c : UInt64) : WBM WPort := do wbCmp .ne x (← wbConst c)
private def wbLtK (x : WPort) (c : UInt64) : WBM WPort := do wbCmp .ult x (← wbConst c)
private def wbLeK (x : WPort) (c : UInt64) : WBM WPort := do wbCmp .ule x (← wbConst c)
private def wbGtK (x : WPort) (c : UInt64) : WBM WPort := do wbCmp .ugt x (← wbConst c)
private def wbGeK (x : WPort) (c : UInt64) : WBM WPort := do wbCmp .uge x (← wbConst c)
private def wbNot (x : WPort) : WBM WPort := wbEqK x 0

private def wbLsl (x : WPort) (s : Nat) : WBM WPort :=
  if s == 0 then pure x else wbShift .lsl x s
private def wbLsr (x : WPort) (s : Nat) : WBM WPort :=
  if s == 0 then pure x else wbShift .lsr x s

private def F32_QNAN : UInt64 := 0x7FC00000
private def BF16_QNAN : UInt64 := 0x7FC0

private def sfShr32Var (x s : WPort) : WBM WPort := do
  let mut cur := x
  for (shift, bitMask) in [(1, (1 : UInt64)), (2, 2), (4, 4), (8, 8), (16, 16)] do
    let bit ← wbBandK s bitMask
    let sh ← wbLsr cur shift
    cur ← wbSelect bit sh cur
  pure cur

private def sfShlVar5 (x s : WPort) : WBM WPort := do
  let mut cur := x
  for (shift, bitMask) in [(1, (1 : UInt64)), (2, 2), (4, 4), (8, 8), (16, 16)] do
    let bit ← wbBandK s bitMask
    let sh ← wbLsl cur shift
    cur ← wbSelect bit sh cur
  pure cur

/-- `x >> s` with its low bit set when a nonzero bit was shifted out, for `s < 32`. The lost bits are
collected in one bit beside the shift and joined at the end. -/
private def sfShr64Sticky (x s : WPort) : WBM WPort := do
  let mut cur := x
  let mut lost ← wbConst 0
  for (shift, mask) in [(1, (1 : UInt64)), (2, 3), (4, 15), (8, 255), (16, 65535)] do
    let bit ← wbBandK s shift.toUInt64
    let dropped ← wbNeK (← wbBandK cur mask) 0
    let (cur', lost') ← wbSelect2 bit (← wbLsr cur shift, ← wbBin .or lost dropped) (cur, lost)
    cur := cur'; lost := lost'
  wbBin .or cur lost

private def sfClz32 (x0 : WPort) : WBM (WPort × WPort) := do
  let mut x := x0
  let mut lz ← wbConst 0
  for (shift, mask) in [
      (16, (0xFFFF0000 : UInt64)),
      (8, 0xFF000000),
      (4, 0xF0000000),
      (2, 0xC0000000),
      (1, 0x80000000)] do
    let hi ← wbBandK x mask
    let isZ ← wbEqK hi 0
    let xSh ← wbLsl x shift
    let lzAdd ← wbAddK lz shift.toUInt64
    let (nx, nlz) ← wbSelect2 isZ (xSh, lzAdd) (x, lz)
    x := nx; lz := nlz
  pure (lz, x)

/-- Flip bit 31 of a word below `2^32`, as `x + 2^31 - 2^32 * (x >> 31)`. -/
private def sfF32Neg (x : WPort) : WBM WPort := do
  wbBin .sub (← wbAddK x 0x80000000) (← wbLsl (← wbLsr x 31) 32)
private def sfBf16Neg (x : WPort) : WBM WPort := wbBxorK x 0x8000
private def sfBf16ToF32 (x : WPort) : WBM WPort := do wbLsl (← wbBandK x 0xFFFF) 16

private def sfF32ToBf16 (x : WPort) : WBM WPort := do
  let mag ← wbBandK x 0x7FFFFFFF
  let isNan ← wbGtK mag 0x7F800000
  let hi16 ← wbLsr x 16
  let lsb ← wbBandK hi16 1
  let bias ← wbAddK lsb 0x7FFF
  let sum ← wbBin .add x bias
  let sumHi ← wbLsr sum 16
  let rounded ← wbBandK sumHi 0xFFFF
  let qnan ← wbConst BF16_QNAN
  wbSelect isNan qnan rounded

private def sfBf16x2Pack (lo hi : WPort) : WBM WPort := do
  let lo' ← wbBandK lo 0xFFFF
  let hi' ← wbBandK hi 0xFFFF
  let hiSh ← wbLsl hi' 16
  wbBin .add lo' hiSh

/-- A key whose unsigned order is the order of floats that are not NaN: `2^31 + x` for `x ≥ 0`,
`2^32 - 1 - x` (every bit flipped) for `x < 0`, and one key for both zeros. -/
private def sfF32OrderKey (x : WPort) : WBM WPort := do
  let mag ← wbBandK x 0x7FFFFFFF
  let isZ ← wbEqK mag 0
  let norm ← wbSelect isZ (← wbConst 0) x
  let neg ← wbLsr norm 31
  wbSelect neg (← wbKSub 0xFFFFFFFF norm) (← wbAddK norm 0x80000000)

private partial def sfF32Cmp (op : CatPrim) (a b : WPort) : WBM WPort := do
  let magA ← wbBandK a 0x7FFFFFFF
  let magB ← wbBandK b 0x7FFFFFFF
  let nanA ← wbGtK magA 0x7F800000
  let nanB ← wbGtK magB 0x7F800000
  let anyNan ← wbBin .or nanA nanB
  let noNan ← wbNot anyNan
  match op with
  | .f32Equal =>
    let magOr ← wbBin .or magA magB
    let bothZ ← wbEqK magOr 0
    let same ← wbCmp .eq a b
    let eqv ← wbBin .or bothZ same
    wbBin .and noNan eqv
  | .f32NotEqual => wbNot (← sfF32Cmp .f32Equal a b)
  | .f32Less | .f32LessEqual | .f32Greater | .f32GreaterEqual =>
    let ka ← sfF32OrderKey a
    let kb ← sfF32OrderKey b
    let ord ← match op with
      | .f32Less => wbCmp .ult ka kb
      | .f32LessEqual => wbCmp .ule ka kb
      | .f32Greater => wbCmp .ugt ka kb
      | _ => wbCmp .uge ka kb
    wbBin .and noNan ord
  | .f32Min => wbSelect (← sfF32Cmp .f32Less a b) a b
  | .f32Max => wbSelect (← sfF32Cmp .f32Greater a b) a b
  | _ => throw (.unsupported "f32_cmp" "unexpected op")

private def sfU32ToF32 (x0 : WPort) : WBM WPort := do
  let x ← wbBandK x0 0xFFFFFFFF
  let isZ ← wbEqK x 0
  wbIte1 isZ [x] (fun _ => wbConst 0) fun a => do
    let (lz, norm) ← sfClz32 (a.getD 0 (.inp 0))
    let exp ← wbKSub 158 lz
    let normHi ← wbLsr norm 8
    let sig ← wbBandK normHi 0x7FFFFF
    let rem ← wbBandK norm 0xFF
    let gtH ← wbGtK rem 0x80
    let eqH ← wbEqK rem 0x80
    let lsb ← wbBandK sig 1
    let tie ← wbBin .and eqH lsb
    let rup ← wbBin .or gtH tie
    let expSh ← wbLsl exp 23
    let base ← wbBin .add expSh sig
    wbBin .add base rup

private def sfRoundToU32 (x0 : WPort) : WBM WPort := do
  let x ← wbBandK x0 0xFFFFFFFF
  let sign ← wbLsr x 31
  let mag ← wbBandK x 0x7FFFFFFF
  let xSh23 ← wbLsr x 23
  let exp ← wbBandK xSh23 0xFF
  let frac ← wbBandK x 0x7FFFFF
  let isZ ← wbEqK mag 0
  let nonneg ← wbEqK sign 0
  let expOk ← wbLtK exp 159
  let inRange ← wbBin .and nonneg expOk
  let ok ← wbBin .or isZ inRange
  wbAssertNz ok
  let lt126 ← wbLtK exp 126
  wbIte1 lt126 [exp, frac] (fun _ => wbConst 0) fun a => do
    let exp := a.getD 0 (.inp 0); let frac := a.getD 1 (.inp 0)
    let is126 ← wbEqK exp 126
    wbIte1 is126 [exp, frac] (fun a => wbNeK (a.getD 1 (.inp 0)) 0) fun a => do
      let exp := a.getD 0 (.inp 0); let frac := a.getD 1 (.inp 0)
      let sig ← wbAddK frac 0x800000
      let le150 ← wbLeK exp 150
      wbIte1 le150 [exp, sig]
        (fun a => do
          let shift ← wbKSub 150 (a.getD 0 (.inp 0))
          let sig := a.getD 1 (.inp 0)
          let isS0 ← wbEqK shift 0
          wbIte1 isS0 [shift, sig] (fun a => pure (a.getD 1 (.inp 0))) fun a => do
            let shift := a.getD 0 (.inp 0); let sig := a.getD 1 (.inp 0)
            let intPart ← sfShr32Var sig shift
            let sm1 ← wbSubK shift 1
            let one ← wbConst 1
            let half ← sfShlVar5 one sm1
            let full ← sfShlVar5 one shift
            let mask ← wbSubK full 1
            let rem ← wbBin .and sig mask
            let gtH ← wbCmp .ugt rem half
            let eqH ← wbCmp .eq rem half
            let odd ← wbBandK intPart 1
            let tie ← wbBin .and eqH odd
            let inc ← wbBin .or gtH tie
            wbBin .add intPart inc)
        (fun a => do
          let lshift ← wbSubK (a.getD 0 (.inp 0)) 150
          let res ← sfShlVar5 (a.getD 1 (.inp 0)) lshift
          wbBandK res 0xFFFFFFFF)

private def sfPackF32 (outSign eOff256 sig27 : WPort) : WBM WPort := do
  let isNorm ← wbGeK eOff256 257
  wbIte1 isNorm [outSign, eOff256, sig27]
    (fun a => do
      let os := a.getD 0 (.inp 0); let eo := a.getD 1 (.inp 0); let s27 := a.getD 2 (.inp 0)
      let ovf ← wbGeK eo 511
      wbIte1 ovf [os, eo, s27] (fun a => wbAddK (a.getD 0 (.inp 0)) 0x7F800000) fun a => do
        let os := a.getD 0 (.inp 0); let eo := a.getD 1 (.inp 0); let s27 := a.getD 2 (.inp 0)
        let rem3 ← wbBandK s27 7
        let sig24 ← wbLsr s27 3
        let gt4 ← wbGtK rem3 4
        let eq4 ← wbEqK rem3 4
        let odd ← wbBandK sig24 1
        let tie ← wbBin .and eq4 odd
        let rup ← wbBin .or gt4 tie
        let rounded ← wbBin .add sig24 rup
        let em1 ← wbSubK eo 257
        let eSh ← wbLsl em1 23
        let mag ← wbBin .add eSh rounded
        wbBin .add os mag)
    (fun a => do
      let os := a.getD 0 (.inp 0); let eo := a.getD 1 (.inp 0); let s27 := a.getD 2 (.inp 0)
      let shift ← wbKSub 257 eo
      let tooSmall ← wbGeK shift 28
      wbIte1 tooSmall [os, shift, s27] (fun a => pure (a.getD 0 (.inp 0))) fun a => do
        let os := a.getD 0 (.inp 0); let sh := a.getD 1 (.inp 0); let s27 := a.getD 2 (.inp 0)
        let shifted ← sfShr64Sticky s27 sh
        let rem3 ← wbBandK shifted 7
        let sig24 ← wbLsr shifted 3
        let gt4 ← wbGtK rem3 4
        let eq4 ← wbEqK rem3 4
        let odd ← wbBandK sig24 1
        let tie ← wbBin .and eq4 odd
        let rup ← wbBin .or gt4 tie
        let mag ← wbBin .add sig24 rup
        wbBin .add os mag)

private def sfNormalizeF32 (exp frac : WPort) : WBM (WPort × WPort) := do
  let isSub ← wbEqK exp 0
  wbIte2 isSub [exp, frac]
    (fun a => do
      let (lz, norm) ← sfClz32 (a.getD 1 (.inp 0))
      let eOff ← wbKSub 265 lz
      let mant ← wbLsr norm 8
      pure (eOff, mant))
    (fun a => do
      let eOff ← wbAddK (a.getD 0 (.inp 0)) 256
      let mant ← wbAddK (a.getD 1 (.inp 0)) 0x800000
      pure (eOff, mant))

private def sfF32Mul (a b : WPort) : WBM WPort := do
  let sa ← wbLsr a 31
  let ea ← wbBandK (← wbLsr a 23) 0xFF
  let fa ← wbBandK a 0x7FFFFF
  let sb ← wbLsr b 31
  let eb ← wbBandK (← wbLsr b 23) 0xFF
  let fb ← wbBandK b 0x7FFFFF
  let outSign ← wbLsl (← wbBin .xor sa sb) 31
  let aZero ← wbEqK (← wbBandK a 0x7FFFFFFF) 0
  let bZero ← wbEqK (← wbBandK b 0x7FFFFFFF) 0
  let ea255 ← wbEqK ea 255
  let eb255 ← wbEqK eb 255
  let faZ ← wbEqK fa 0; let fbZ ← wbEqK fb 0
  let faNz ← wbNeK fa 0; let fbNz ← wbNeK fb 0
  let aInf ← wbBin .and ea255 faZ
  let bInf ← wbBin .and eb255 fbZ
  let aNan ← wbBin .and ea255 faNz
  let bNan ← wbBin .and eb255 fbNz
  let iz1 ← wbBin .and aInf bZero
  let iz2 ← wbBin .and bInf aZero
  let infZero ← wbBin .or iz1 iz2
  let anyNan ← wbBin .or aNan bNan
  let resNan ← wbBin .or anyNan infZero
  let resInf ← wbBin .or aInf bInf
  let resZero ← wbBin .or aZero bZero
  let special ← wbBin .or (← wbBin .or resNan resInf) resZero
  wbIte1 special [resNan, resInf, outSign, ea, fa, eb, fb]
    (fun v => do
      let rn := v.getD 0 (.inp 0); let ri := v.getD 1 (.inp 0); let os := v.getD 2 (.inp 0)
      let qnan ← wbConst F32_QNAN
      let inf ← wbAddK os 0x7F800000
      let nonNan ← wbSelect ri inf os
      wbSelect rn qnan nonNan)
    (fun v => do
      let os := v.getD 2 (.inp 0)
      let (eA, mA) ← sfNormalizeF32 (v.getD 3 (.inp 0)) (v.getD 4 (.inp 0))
      let (eB, mB) ← sfNormalizeF32 (v.getD 5 (.inp 0)) (v.getD 6 (.inp 0))
      let prod ← wbBin .mul mA mB
      let carry ← wbLsr prod 47
      let st20 ← wbNeK (← wbBandK prod 0xFFFFF) 0
      let sigC0 ← wbBin .or (← wbLsr prod 20) st20
      let st21 ← wbNeK (← wbBandK prod 0x1FFFFF) 0
      let sigC1 ← wbBin .or (← wbLsr prod 21) st21
      let sig27 ← wbSelect carry sigC1 sigC0
      let eProd ← wbSubK (← wbBin .add (← wbBin .add eA eB) carry) 383
      sfPackF32 os eProd sig27)

private def sfF32Div (a b : WPort) : WBM WPort := do
  let sa ← wbLsr a 31
  let ea ← wbBandK (← wbLsr a 23) 0xFF
  let fa ← wbBandK a 0x7FFFFF
  let sb ← wbLsr b 31
  let eb ← wbBandK (← wbLsr b 23) 0xFF
  let fb ← wbBandK b 0x7FFFFF
  let outSign ← wbLsl (← wbBin .xor sa sb) 31
  let aZero ← wbEqK (← wbBandK a 0x7FFFFFFF) 0
  let bZero ← wbEqK (← wbBandK b 0x7FFFFFFF) 0
  let ea255 ← wbEqK ea 255; let eb255 ← wbEqK eb 255
  let faZ ← wbEqK fa 0; let fbZ ← wbEqK fb 0
  let faNz ← wbNeK fa 0; let fbNz ← wbNeK fb 0
  let aInf ← wbBin .and ea255 faZ
  let bInf ← wbBin .and eb255 fbZ
  let aNan ← wbBin .and ea255 faNz
  let bNan ← wbBin .and eb255 fbNz
  let indet ← wbBin .or (← wbBin .and aInf bInf) (← wbBin .and aZero bZero)
  let resNan ← wbBin .or (← wbBin .or aNan bNan) indet
  let resInf ← wbBin .or aInf bZero
  let resZero ← wbBin .or aZero bInf
  let special ← wbBin .or (← wbBin .or resNan resInf) resZero
  wbIte1 special [resNan, resInf, outSign, ea, fa, eb, fb]
    (fun v => do
      let rn := v.getD 0 (.inp 0); let ri := v.getD 1 (.inp 0); let os := v.getD 2 (.inp 0)
      let qnan ← wbConst F32_QNAN
      let inf ← wbAddK os 0x7F800000
      let nonNan ← wbSelect ri inf os
      wbSelect rn qnan nonNan)
    (fun v => do
      let os := v.getD 2 (.inp 0)
      let (eA, mA) ← sfNormalizeF32 (v.getD 3 (.inp 0)) (v.getD 4 (.inp 0))
      let (eB, mB) ← sfNormalizeF32 (v.getD 5 (.inp 0)) (v.getD 6 (.inp 0))
      let isLt ← wbCmp .ult mA mB
      let num ← wbSelect isLt (← wbLsl mA 26) (← wbLsl mA 25)
      let q ← wbBin .udiv num mB
      let r ← wbBin .urem num mB
      let sig27 ← wbBin .add (← wbLsl q 1) (← wbNeK r 0)
      let eDiv ← wbBin .sub (← wbAddK eA 383) (← wbBin .add eB isLt)
      sfPackF32 os eDiv sig27)

private def sfF32Add (a b : WPort) : WBM WPort := do
  let sa ← wbLsr a 31
  let magA ← wbBandK a 0x7FFFFFFF
  let ea ← wbBandK (← wbLsr a 23) 0xFF
  let fa ← wbBandK a 0x7FFFFF
  let sb ← wbLsr b 31
  let magB ← wbBandK b 0x7FFFFFFF
  let eb ← wbBandK (← wbLsr b 23) 0xFF
  let fb ← wbBandK b 0x7FFFFF
  let aZero ← wbEqK magA 0; let bZero ← wbEqK magB 0
  let ea255 ← wbEqK ea 255; let eb255 ← wbEqK eb 255
  let faZ ← wbEqK fa 0; let fbZ ← wbEqK fb 0
  let faNz ← wbNeK fa 0; let fbNz ← wbNeK fb 0
  let aInf ← wbBin .and ea255 faZ; let bInf ← wbBin .and eb255 fbZ
  let aNan ← wbBin .and ea255 faNz; let bNan ← wbBin .and eb255 fbNz
  let oppInf ← wbBin .and (← wbBin .and aInf bInf) (← wbCmp .ne sa sb)
  let resNan ← wbBin .or (← wbBin .or aNan bNan) oppInf
  let bothZero ← wbBin .and aZero bZero
  let anyInf ← wbBin .or aInf bInf
  let special ← wbBin .or (← wbBin .or resNan anyInf) bothZero
  wbIte1 special [resNan, aInf, bInf, a, b, sa, sb, magA, magB]
    (fun v => do
      let qnan ← wbConst F32_QNAN
      let zeroSign ← wbLsl (← wbBin .and (v.getD 5 (.inp 0)) (v.getD 6 (.inp 0))) 31
      let r1 ← wbSelect (v.getD 2 (.inp 0)) (v.getD 4 (.inp 0)) zeroSign
      let r2 ← wbSelect (v.getD 1 (.inp 0)) (v.getD 3 (.inp 0)) r1
      wbSelect (v.getD 0 (.inp 0)) qnan r2)
    (fun v => do
      let va := v.getD 3 (.inp 0); let vb := v.getD 4 (.inp 0)
      let swap ← wbCmp .ult (v.getD 7 (.inp 0)) (v.getD 8 (.inp 0))
      let (x, y) ← wbSelect2 swap (vb, va) (va, vb)
      let sx ← wbLsr x 31
      let ex ← wbBandK (← wbLsr x 23) 0xFF
      let fx ← wbBandK x 0x7FFFFF
      let sy ← wbLsr y 31
      let ey ← wbBandK (← wbLsr y 23) 0xFF
      let fy ← wbBandK y 0x7FFFFF
      let outSign ← wbLsl sx 31
      let exZ ← wbEqK ex 0; let eyZ ← wbEqK ey 0
      let one ← wbConst 1
      let effEx ← wbSelect exZ one ex
      let effEy ← wbSelect eyZ one ey
      let mx ← wbSelect exZ fx (← wbAddK fx 0x800000)
      let my ← wbSelect eyZ fy (← wbAddK fy 0x800000)
      let ax ← wbLsl mx 3; let ay ← wbLsl my 3
      let d ← wbBin .sub effEx effEy
      let bigD ← wbGeK d 27
      let ayAl ← wbIte1 bigD [ay, d]
        (fun w => wbNeK (w.getD 0 (.inp 0)) 0)
        (fun w => do sfShr64Sticky (w.getD 0 (.inp 0)) (← wbBandK (w.getD 1 (.inp 0)) 31))
      let sameSign ← wbCmp .eq sx sy
      wbIte1 sameSign [outSign, exZ, effEx, ax, ayAl]
        (fun w => do
          let os := w.getD 0 (.inp 0); let exZ := w.getD 1 (.inp 0)
          let effEx := w.getD 2 (.inp 0)
          let sum ← wbBin .add (w.getD 3 (.inp 0)) (w.getD 4 (.inp 0))
          wbIte1 exZ [os, effEx, sum]
            (fun u => do wbBin .add (u.getD 0 (.inp 0)) (← wbLsr (u.getD 2 (.inp 0)) 3))
            (fun u => do
              let os := u.getD 0 (.inp 0); let ee := u.getD 1 (.inp 0); let sum := u.getD 2 (.inp 0)
              let carry ← wbNeK (← wbBandK sum ((1 : UInt64) <<< 27)) 0
              let shifted ← wbBin .or (← wbLsr sum 1) (← wbBandK sum 1)
              let sig27 ← wbSelect carry shifted sum
              let eOff ← wbBin .add (← wbAddK ee 256) carry
              sfPackF32 os eOff sig27))
        (fun w => do
          let os := w.getD 0 (.inp 0); let effEx := w.getD 2 (.inp 0)
          let diff ← wbBin .sub (w.getD 3 (.inp 0)) (w.getD 4 (.inp 0))
          let isZ ← wbEqK diff 0
          wbIte1 isZ [os, effEx, diff] (fun _ => wbConst 0) fun u => do
            let os := u.getD 0 (.inp 0); let ee := u.getD 1 (.inp 0); let diff := u.getD 2 (.inp 0)
            let (lz, _) ← sfClz32 diff
            let need ← wbSubK lz 5
            let maxSh ← wbSubK ee 1
            let canNorm ← wbCmp .ule need maxSh
            wbIte1 canNorm [os, ee, diff, need, maxSh]
              (fun q => do
                let os := q.getD 0 (.inp 0); let ee := q.getD 1 (.inp 0)
                let diff := q.getD 2 (.inp 0); let need := q.getD 3 (.inp 0)
                let sig27 ← sfShlVar5 diff need
                let eOff ← wbBin .sub (← wbAddK ee 256) need
                sfPackF32 os eOff sig27)
              (fun q => do
                let os := q.getD 0 (.inp 0); let diff := q.getD 2 (.inp 0); let ms := q.getD 4 (.inp 0)
                let sub27 ← sfShlVar5 diff ms
                let rem3 ← wbBandK sub27 7
                let sig24 ← wbLsr sub27 3
                let gt4 ← wbGtK rem3 4
                let eq4 ← wbEqK rem3 4
                let odd ← wbBandK sig24 1
                let tie ← wbBin .and eq4 odd
                let rup ← wbBin .or gt4 tie
                let mag ← wbBin .add sig24 rup
                wbBin .add os mag)))

private def sfF32Sub (a b : WPort) : WBM WPort := do sfF32Add a (← sfF32Neg b)

private def sfBf16Bin (op : CatPrim) (a b : WPort) : WBM WPort := do
  let fa ← sfBf16ToF32 a
  let fb ← sfBf16ToF32 b
  let res ← match op with
    | .bf16Add => sfF32Add fa fb
    | .bf16Sub => sfF32Sub fa fb
    | .bf16Mul => sfF32Mul fa fb
    | _ => sfF32Div fa fb
  sfF32ToBf16 res

private def sfBf16Cmp (op : CatPrim) (a b : WPort) : WBM WPort := do
  let fa ← sfBf16ToF32 a
  let fb ← sfBf16ToF32 b
  match op with
  | .bf16Min => wbSelect (← sfF32Cmp .f32Less fa fb) a b
  | .bf16Max => wbSelect (← sfF32Cmp .f32Greater fa fb) a b
  | .bf16Less => sfF32Cmp .f32Less fa fb
  | .bf16LessEqual => sfF32Cmp .f32LessEqual fa fb
  | .bf16Greater => sfF32Cmp .f32Greater fa fb
  | .bf16GreaterEqual => sfF32Cmp .f32GreaterEqual fa fb
  | .bf16Equal => sfF32Cmp .f32Equal fa fb
  | _ => sfF32Cmp .f32NotEqual fa fb

private def wbPrimNode (p : CatPrim) (x y : WPort) : WBM WPort :=
  match p with
  | .add => wbBin .add x y
  | .sub => wbBin .sub x y
  | .mul => wbBin .mul x y
  | .and | .bitAnd => wbBin .and x y
  | .or | .bitOr => wbBin .or x y
  | .bitXor => wbBin .xor x y
  | .div | .u32Div => do wbAssertNz y; wbBin .udiv x y
  | .rem | .u32Rem => do wbAssertNz y; wbBin .urem x y
  | .lsl k => wbShift .lsl x k
  | .lsr k => wbShift .lsr x k
  | .asr k => wbShift .asr x k
  | .less => wbCmp .ult x y
  | .lessEqual => wbCmp .ule x y
  | .greater => wbCmp .ugt x y
  | .greaterEqual => wbCmp .uge x y
  | .equal => wbCmp .eq x y
  | .notEqual => wbCmp .ne x y
  | .min => do wbSelect (← wbCmp .ult x y) x y
  | .max => do wbSelect (← wbCmp .ugt x y) x y
  | .ceilDivU64 | .u32CeilDiv => do
    wbAssertNz y
    let q ← wbBin .udiv x y
    let r ← wbBin .urem x y
    let nz ← wbNeK r 0
    let sum ← wbBin .add q nz
    if p == .u32CeilDiv then wbBandK sum 0xFFFFFFFF else pure sum
  | .u32Add => do wbBandK (← wbBin .add x y) 0xFFFFFFFF
  | .u32Sub => do
    let xb ← wbAddK x ((1 : UInt64) <<< 32)
    wbBandK (← wbBin .sub xb y) 0xFFFFFFFF
  | .u32Mul => do wbBandK (← wbBin .mul x y) 0xFFFFFFFF
  | .u64ToU32 => do
    let ok ← wbLeK x 0xFFFFFFFF
    wbAssertNz ok
    wbBandK x 0xFFFFFFFF
  | .u32ShiftRight => do
    let ok ← wbLtK y 32
    wbAssertNz ok
    match ← wbKnown y with
    | some k => if k < 32 then wbLsr x k.toNat else sfShr32Var x y
    | none => sfShr32Var x y
  | .u32ToF32 => sfU32ToF32 x
  | .f32RoundToU32 => sfRoundToU32 x
  | .f32Add => sfF32Add x y
  | .f32Sub => sfF32Sub x y
  | .f32Mul => sfF32Mul x y
  | .f32Div => sfF32Div x y
  | .f32Neg => sfF32Neg x
  | .f32Less | .f32LessEqual | .f32Greater | .f32GreaterEqual
  | .f32Equal | .f32NotEqual | .f32Min | .f32Max => sfF32Cmp p x y
  | .bf16Add | .bf16Sub | .bf16Mul | .bf16Div => sfBf16Bin p x y
  | .bf16Neg => sfBf16Neg x
  | .bf16Less | .bf16LessEqual | .bf16Greater | .bf16GreaterEqual
  | .bf16Equal | .bf16NotEqual | .bf16Min | .bf16Max => sfBf16Cmp p x y
  | .bf16ToF32 => sfBf16ToF32 x
  | .f32ToBf16 => sfF32ToBf16 x
  | .bf16x2Pack => sfBf16x2Pack x y
  | .bf16x2Low => wbBandK x 0xFFFF
  | .bf16x2High => do wbBandK (← wbLsr x 16) 0xFFFF

/-- One operation, and its value when both operands are known. -/
private def wbPrim (p : CatPrim) (x y : WPort) : WBM WPort := do
  let r ← wbPrimNode p x y
  if let some a ← wbKnown x then
    if let some b ← wbKnown y then
      if let some c := foldConst p a b then wbLearn r c
  pure r

/-! ### Evaluation with hardware `UInt64` and `Float32` -/

private def canonF32 (f : Float32) : UInt64 :=
  if f.isNaN then F32_QNAN else f.toBits.toUInt64

private def evalBf16ToF32 (b : UInt64) : Float32 :=
  Float32.ofBits ((b.toUInt32 &&& 0xFFFF) <<< 16)

private def evalF32ToBf16 (x : UInt64) : UInt64 :=
  let u := x.toUInt32
  if (u &&& 0x7FFFFFFF) > 0x7F800000 then BF16_QNAN
  else
    let lsb := (u >>> 16) &&& 1
    let rounded := (u + 0x7FFF + lsb) >>> 16
    (rounded &&& 0xFFFF).toUInt64

private def evalPrimDirect (p : CatPrim) (x y : UInt64) : CM UInt64 := do
  let fx := Float32.ofBits x.toUInt32
  let fy := Float32.ofBits y.toUInt32
  let bx := evalBf16ToF32 x
  let by_ := evalBf16ToF32 y
  match p with
  | .add => pure (x + y)
  | .sub => pure (x - y)
  | .mul => pure (x * y)
  | .div => if y == 0 then throw (.trap s!"{x} / 0") else pure (x / y)
  | .rem => if y == 0 then throw (.trap s!"{x} % 0") else pure (x % y)
  | .ceilDivU64 =>
    if y == 0 then throw (.trap s!"ceil_div({x}, 0)")
    else pure ((x / y) + (if x % y != 0 then 1 else 0))
  | .bitAnd => pure (x &&& y)
  | .bitOr => pure (x ||| y)
  | .bitXor => pure (x ^^^ y)
  | .lsl k => pure (x <<< k.toUInt64)
  | .lsr k => pure (x >>> k.toUInt64)
  | .asr k => pure (BitVec.sshiftRight x.toBitVec k).toNat.toUInt64
  | .less => pure (if x < y then 1 else 0)
  | .lessEqual => pure (if x ≤ y then 1 else 0)
  | .greater => pure (if y < x then 1 else 0)
  | .greaterEqual => pure (if y ≤ x then 1 else 0)
  | .equal => pure (if x == y then 1 else 0)
  | .notEqual => pure (if x != y then 1 else 0)
  | .min => pure (if x < y then x else y)
  | .max => pure (if y < x then x else y)
  | .and => pure (if x != 0 && y != 0 then 1 else 0)
  | .or => pure (if x != 0 || y != 0 then 1 else 0)
  | .u32Add => pure (x.toUInt32 + y.toUInt32).toUInt64
  | .u32Sub => pure (x.toUInt32 - y.toUInt32).toUInt64
  | .u32Mul => pure (x.toUInt32 * y.toUInt32).toUInt64
  | .u32Div =>
    let b := y.toUInt32
    if b == 0 then throw (.trap s!"{x.toUInt32}u32 / 0") else pure (x.toUInt32 / b).toUInt64
  | .u32Rem =>
    let b := y.toUInt32
    if b == 0 then throw (.trap s!"{x.toUInt32}u32 % 0") else pure (x.toUInt32 % b).toUInt64
  | .u32CeilDiv =>
    let a := x.toUInt32; let b := y.toUInt32
    if b == 0 then throw (.trap s!"ceil_div_u32({a}, 0)")
    else pure ((a / b) + (if a % b != 0 then 1 else 0)).toUInt64
  | .u32ShiftRight =>
    if y ≥ 32 then throw (.trap s!"u32 shift_right by {y} >= 32")
    else pure (x.toUInt32 >>> y.toUInt32).toUInt64
  | .u64ToU32 =>
    if x > 0xFFFFFFFF then throw (.trap s!"u64_to_u32 overflow: {x}") else pure x
  | .u32ToF32 => pure (Float32.ofNat x.toUInt32.toNat).toBits.toUInt64
  | .f32RoundToU32 =>
    let f64 := fx.toFloat
    if !(fx ≥ 0.0 && f64 ≤ (4294967295.0 : Float)) then
      throw (.trap s!"round_to_u32 out of range")
    let resNat := f64.toUInt64.toNat
    let resF := Float32.ofNat resNat
    let frac := fx - resF
    let half : Float32 := Float32.ofBits 0x3F000000
    let mut r := resNat
    if frac > half || (frac == half && (r % 2 == 1)) then
      if r == 4294967295 then throw (.trap "round_to_u32 overflow")
      r := r + 1
    pure r.toUInt64
  | .f32Add => pure (canonF32 (fx + fy))
  | .f32Sub => pure (canonF32 (fx - fy))
  | .f32Mul => pure (canonF32 (fx * fy))
  | .f32Div => pure (canonF32 (fx / fy))
  | .f32Neg => pure (x.toUInt32 ^^^ 0x80000000).toUInt64
  | .f32Less => pure (if fx < fy then 1 else 0)
  | .f32LessEqual => pure (if fx ≤ fy then 1 else 0)
  | .f32Greater => pure (if fy < fx then 1 else 0)
  | .f32GreaterEqual => pure (if fy ≤ fx then 1 else 0)
  | .f32Equal => pure (if fx == fy then 1 else 0)
  | .f32NotEqual => pure (if !(fx == fy) then 1 else 0)
  | .f32Min => pure (if fx < fy then x &&& 0xFFFFFFFF else y &&& 0xFFFFFFFF)
  | .f32Max => pure (if fy < fx then x &&& 0xFFFFFFFF else y &&& 0xFFFFFFFF)
  | .bf16Add => pure (evalF32ToBf16 (canonF32 (bx + by_)))
  | .bf16Sub => pure (evalF32ToBf16 (canonF32 (bx - by_)))
  | .bf16Mul => pure (evalF32ToBf16 (canonF32 (bx * by_)))
  | .bf16Div => pure (evalF32ToBf16 (canonF32 (bx / by_)))
  | .bf16Neg => pure ((x &&& 0xFFFF) ^^^ 0x8000)
  | .bf16Less => pure (if bx < by_ then 1 else 0)
  | .bf16LessEqual => pure (if bx ≤ by_ then 1 else 0)
  | .bf16Greater => pure (if by_ < bx then 1 else 0)
  | .bf16GreaterEqual => pure (if by_ ≤ bx then 1 else 0)
  | .bf16Equal => pure (if bx == by_ then 1 else 0)
  | .bf16NotEqual => pure (if !(bx == by_) then 1 else 0)
  | .bf16Min => pure (if bx < by_ then x &&& 0xFFFF else y &&& 0xFFFF)
  | .bf16Max => pure (if by_ < bx then x &&& 0xFFFF else y &&& 0xFFFF)
  | .bf16ToF32 => pure ((x.toUInt32 &&& 0xFFFF) <<< 16).toUInt64
  | .f32ToBf16 => pure (evalF32ToBf16 x)
  | .bf16x2Pack => pure ((x &&& (0xFFFF : UInt64)) ||| ((y &&& (0xFFFF : UInt64)) <<< 16))
  | .bf16x2Low => pure (x &&& (0xFFFF : UInt64))
  | .bf16x2High => pure ((x >>> 16) &&& (0xFFFF : UInt64))

private instance : Inhabited WPort := ⟨.inp 0⟩

private instance : Inhabited WPort := ⟨.inp 0⟩

/-! ### Walking a program

One traversal serves both backends: it either adds nodes to a `WRegion` or computes with words. It
visits operations in the order upstream code generation emits them (rounds of ready operations, by
edge number within a round), so memory operations that no data orders happen in the same order. -/

private structure CatenaBackend (M : Type → Type) (V : Type) where
  konst : UInt64 → M V
  prim : CatPrim → V → V → M V
  assertNz : V → M Unit
  /-- `cond p args arm`: `arm 0` when `p` is not zero, else `arm 1`. -/
  cond : V → List V → (Nat → List V → M (List V)) → M (List V)
  /-- `loop n fixed state body`: `body fixed i state` for `i = 0, .., n - 1`. -/
  loop : V → List V → List V → (List V → V → List V → M (List V)) → M (List V)
  ramLoad : V → M V
  ramStore : V → V → M Unit
  /-- Called with the size in bytes of every element read or written. -/
  access : Nat → M Unit
  allowRamDeref : Bool

/-- A walk that only finds the smallest element read or written: loop bodies are walked once and
both arms of a conditional. -/
private def sizeBackend : CatenaBackend (StateT Nat (Except CatenaErr)) Unit where
  konst := fun _ => pure ()
  prim := fun _ _ _ => pure ()
  assertNz := fun _ => pure ()
  cond := fun _ args arm => do
    let _ ← arm 0 args
    arm 1 args
  loop := fun _ fixed state body => body fixed () state
  ramLoad := fun _ => pure ()
  ramStore := fun _ _ => pure ()
  access := fun size => modify (min size)
  allowRamDeref := true

private def wregionBackend (allowRamDeref : Bool) : CatenaBackend WBM WPort where
  konst := wbConst
  prim := wbPrim
  assertNz := wbAssertNz
  cond := fun pred args arm => wbGamma pred args (arm 0) (arm 1)
  loop := fun n fixed state body => do
    let some trip ← wbKnown n | throw (.unsupported "core.fold" "fold bound is not statically known")
    wbLoop trip.toNat fixed state body
  ramLoad := fun addr => do wbPush1 (.ramLoad (← wbConst 1) addr)
  ramStore := fun addr val => do discard <| wbPush (.ramStore (← wbConst 1) addr val) 0
  access := fun _ => pure ()
  allowRamDeref := allowRamDeref

/-- Memory as a map from cell addresses to cells; an absent cell holds `0`. -/
abbrev CellMem := Std.HashMap UInt64 UInt64

private abbrev EvalM (α : Type) := StateT CellMem (Except CatenaErr) α

private def evalBackend (allowRamDeref : Bool) : CatenaBackend EvalM UInt64 where
  konst := fun c => pure c
  prim := fun p x y => liftM (evalPrimDirect p x y)
  assertNz := fun c => if c == 0 then throw (.trap "assertion failed") else pure ()
  cond := fun pred args arm => arm (if pred == 0 then 1 else 0) args
  loop := fun n fixed state body => do
    let mut s := state
    for i in [0:n.toNat] do s ← body fixed i.toUInt64 s
    pure s
  ramLoad := fun addr => return (← get).getD addr 0
  ramStore := fun addr val => modify (·.insert addr val)
  access := fun _ => pure ()
  allowRamDeref := allowRamDeref

private def MAX_INLINE_DEPTH : Nat := 256

/-- Distribute runtime values over the runtime results of an operation; the others are erased. -/
private def fillResults {V : Type} (op : String) (outTys : List NodeKind)
    (values : List (Rt × List V)) : CM (List (Slot V)) := do
  let mut rem := values
  let mut out : Array (Slot V) := #[]
  for k in outTys do
    match k with
    | .rt r =>
      match rem with
      | (got, ws) :: rest =>
        if got == r then
          out := out.push (.val r ws)
          rem := rest
        else throw (.unsupported op "result type mismatch")
      | [] => throw (.unsupported op "result type mismatch")
    | .erased => out := out.push .erased
    | .func => throw (.unsupported op "function-valued operation result")
  if !rem.isEmpty then throw (.unsupported op "too many runtime results")
  pure out.toList

private def splitGroups {α : Type} (op : String) (items : List α) (sizes : List Nat) : CM (List (List α)) := do
  if sizes.sum != items.length then
    throw (.graph s!"`{op}`: port groups do not cover its operands")
  let mut rest := items
  let mut out : Array (List α) := #[]
  for n in sizes do
    out := out.push (rest.take n)
    rest := rest.drop n
  pure out.toList

private def flattenWords {V : Type} (slots : List (Slot V)) : List V :=
  slots.flatMap fun | .val _ ws => ws | _ => []

private def rebindSlots {V : Type} (template : List (Slot V)) (words : List V) : List (Slot V) :=
  Id.run do
    let mut rem := words
    let mut out : Array (Slot V) := #[]
    for s in template do
      match s with
      | .val r ws =>
        out := out.push (.val r (rem.take ws.length))
        rem := rem.drop ws.length
      | other => out := out.push other
    pure out.toList

private def unflattenResults {V : Type} (rts : List Rt) (words : List V) : List (Rt × List V) :=
  Id.run do
    let mut rem := words
    let mut out : Array (Rt × List V) := #[]
    for r in rts do
      let k := r.wordCount
      out := out.push (r, rem.take k)
      rem := rem.drop k
    pure out.toList

/-! #### Type variables

A definition may be generic; a call binds its type variables from the types of its operands and
results (upstream `Lowerer::call`). -/

private partial def bindObj (pat act : CatenaObj) (b : Std.HashMap Nat CatenaObj) :
    CM (Std.HashMap Nat CatenaObj) := do
  match pat, act with
  | .leaf i, _ =>
    match b.get? i with
    | some prev =>
      if prev == act then pure b
      else throw (.unsupported "call" "inconsistent call type arguments")
    | none => pure (b.insert i act)
  | .node f k xs, .node g l ys =>
    if f != g || k != l || xs.length != ys.length then
      throw (.unsupported "call" "call type mismatch")
    (xs.zip ys).foldlM (fun b (x, y) => bindObj x y b) b
  | .empty, .empty => pure b
  | _, _ => throw (.unsupported "call" "call type mismatch")

private partial def substObj (b : Std.HashMap Nat CatenaObj) : CatenaObj → CatenaObj
  | .leaf i => b.getD i (.leaf i)
  | .node f k xs => .node f k (xs.map (substObj b))
  | .empty => .empty

/-- One more than the largest type variable of `o`, or `n` if that is larger. -/
private partial def leafBound (n : Nat) : CatenaObj → Nat
  | .leaf i => max n (i + 1)
  | .node _ _ xs => xs.foldl leafBound n
  | .empty => n

/-- The node types of `term` at a call with operand types `ins` and result types `outs`. Variables
the call does not determine get names that occur in neither. -/
private def callTypes (name : String) (term : CatenaTerm) (ins outs : List CatenaObj) :
    CM (Array CatenaObj) := do
  if ins.length != term.sources.length || outs.length != term.targets.length then
    throw (.graph s!"`{name}`: call arity mismatch")
  let nodes := term.nodes.toArray
  let mut b : Std.HashMap Nat CatenaObj := {}
  for (n, t) in term.sources.zip ins do b ← bindObj (nodes.getD n .empty) t b
  for (n, t) in term.targets.zip outs do b ← bindObj (nodes.getD n .empty) t b
  let fresh := (ins ++ outs).foldl leafBound 0
  for i in [0:nodes.foldl leafBound 0] do
    if !b.contains i then b := b.insert i (.leaf (fresh + i))
  pure (nodes.map (substObj b))

/-- A callback of a conditional, loop or launch: its definition, with the operands and types it is
called at. -/
private structure ArmPlan (V : Type) where
  name : String
  callee : CatenaTerm
  args : List (Slot V)
  argObjs : List CatenaObj
  outObjs : List CatenaObj
  results : List Rt

/-- Bind a callback as upstream `Callback::new` does: the environment gives the leading operands, and
`supply` gives the runtime values of the others from their types. -/
private def planArm {V : Type} (defsMap : Std.HashMap String CatenaTerm)
    (op : String) (env : List (Slot V)) (envObjs : List CatenaObj)
    (funSlots : List (Slot V)) (funObjs : List CatenaObj)
    (supply : List Rt → CM (List (Rt × List V))) : CM (ArmPlan V) := do
  let ([.func name], [fty]) := (funSlots, funObjs)
    | throw (.unsupported op "expected a statically known function reference")
  let some (domain, codomain) := functionParts fty
    | throw (.unsupported op "expected a converted function type")
  let params := flattenObject domain
  let captures := (env.zip envObjs).filter fun (_, t) => !isUnitObj t
  if captures.length > params.length then throw (.unsupported op "environment exceeds function domain")
  let rest := params.drop captures.length
  let kinds ← rest.mapM nodeKind
  if kinds.contains .func then throw (.unsupported op "function-valued callback parameter")
  let data ← supply (kinds.filterMap fun | .rt r => some r | _ => none)
  let args ← fillResults op kinds data
  let some callee := defsMap.get? name | throw (.unsupported op "callback to a non-definition")
  let outObjs := flattenObject codomain
  let results ← outObjs.filterMapM fun t => do
    match ← nodeKind t with
    | .rt r => pure (some r)
    | .erased => pure none
    | .func => throw (.unsupported op "function-valued callback result")
  pure { name, callee, args := captures.map (·.1) ++ args,
         argObjs := captures.map (·.2) ++ rest, outObjs, results }

private def evalStructOp {M : Type → Type} [Monad M] [MonadExcept CatenaErr M] {V : Type}
    (be : CatenaBackend M V) (op : String) (sop : StructOp)
    (ins : List (Slot V)) (outTys : List NodeKind) : M (List (Slot V)) := do
  let checkGlobal (data len count : V) (size align : Nat) : M Unit := do
    let cap ← be.prim .div len (← be.konst size.toUInt64)
    be.assertNz (← be.prim .lessEqual count cap)
    let z ← be.konst 0
    be.assertNz (← be.prim .or (← be.prim .equal count z) (← be.prim .notEqual data z))
    let rem ← be.prim .rem data (← be.konst align.toUInt64)
    be.assertNz (← be.prim .equal rem z)
  let produced : List (Rt × List V) ← match sop, ins.filterMap Slot.runtime with
    | .memCast size align, [(.memOwn, [data, len])] | .memCast size align, [(.memRef, [data, len])] =>
      let sz ← be.konst size.toUInt64
      be.assertNz (← be.prim .equal (← be.prim .rem len sz) (← be.konst 0))
      let count ← be.prim .div len sz
      checkGlobal data len count size align
      pure [(.u64, [count]), (.global size align, [data, count, len])]
    | .globalFromMem size align, [(.memOwn, [data, len]), (.u64, [count])]
    | .globalFromMem size align, [(.memRef, [data, len]), (.u64, [count])] =>
      checkGlobal data len count size align
      pure [(.global size align, [data, count, len])]
    | .globalToMem, [(.global .., [data, _, len])] => pure [(.memOwn, [data, len])]
    | .globalCastEqual, [(.global sz al, [data, count, len]), (.u64, [want])] =>
      be.assertNz (← be.prim .equal count want)
      pure [(.global sz al, [data, count, len])]
    | .globalSize, [(.global .., [_, count, _])] => pure [(.u64, [count])]
    | .makeGrid, [(.u64, [bx]), (.u64, [bY]), (.u64, [tx]), (.u64, [ty])] =>
      let z ← be.konst 0
      let max32 ← be.konst 0xFFFFFFFF
      for d in [bx, bY, tx, ty] do
        be.assertNz (← be.prim .notEqual d z)
        be.assertNz (← be.prim .lessEqual d max32)
      pure [(.grid, [bx, bY, tx, ty])]
    | .blockIndex, [(.block, [_, _, _, _, x, y, z])] => pure [(.index, [x, y, z])]
    | .inBlockIndex, [(.thread, [_, _, _, _, _, _, _, x, y, z])] => pure [(.index, [x, y, z])]
    | .inGridIndex, [(.thread, [_, _, tx, ty, bix, biy, biz, tix, tiy, tiz])] =>
      let gx ← be.prim .add (← be.prim .mul bix tx) tix
      let gy ← be.prim .add (← be.prim .mul biy ty) tiy
      let gz ← be.prim .add biz tiz
      pure [(.index, [gx, gy, gz])]
    | .indexCoord k, [(.index, iw)] =>
      match iw[k]? with
      | some v => pure [(.u64, [v])]
      | none => throw (.unsupported op "index coordinate out of range")
    | .rowMajor, [(.u64, [r]), (.u64, [c]), (.u64, [rows]), (.u64, [cols])] =>
      be.assertNz (← be.prim .less r rows)
      be.assertNz (← be.prim .less c cols)
      let lim ← be.prim .div (← be.konst 0xFFFFFFFFFFFFFFFF) rows
      be.assertNz (← be.prim .lessEqual cols lim)
      pure [(.u64, [← be.prim .add (← be.prim .mul r cols) c])]
    | _, _ => throw (.unsupported op "unexpected operands")
  match fillResults op outTys produced with
  | .ok v => pure v
  | .error e => throw e

/-! #### Memory

An element of `size` bytes at index `i` of a buffer lies at address `data + size * i`, which the
checks on the buffer make a multiple of `size`. A RAM cell holds `grain` bytes, where `grain` is the
smallest element any memory operation of the kernel touches; a larger element takes several cells,
little-endian. So two accesses overlap exactly when they share a cell. -/

private def cellMask (grain : Nat) : UInt64 := (1 <<< (8 * grain.toUInt64)) - 1

private def globalAddr {M : Type → Type} [Monad M] {V : Type} (be : CatenaBackend M V)
    (size : Nat) (data count idx : V) : M V := do
  be.access size
  be.assertNz (← be.prim .less idx count)
  be.prim .add data (← be.prim .mul idx (← be.konst size.toUInt64))

private def globalRead {M : Type → Type} [Monad M] {V : Type} (be : CatenaBackend M V)
    (grain size : Nat) (data count idx : V) : M V := do
  let addr ← globalAddr be size data count idx
  let mut acc : Option V := none
  for k in [0:size / grain] do
    let cell ← be.ramLoad (← if k == 0 then pure addr
      else do be.prim .add addr (← be.konst (k * grain).toUInt64))
    let cell ← if grain == 8 then pure cell
      else do be.prim .bitAnd cell (← be.konst (cellMask grain))
    acc ← match acc with
      | none => pure (some cell)
      | some a => do pure (some (← be.prim .add a (← be.prim (.lsl (8 * grain * k)) cell cell)))
  match acc with
  | some v => pure v
  | none => be.konst 0

private def globalWrite {M : Type → Type} [Monad M] {V : Type} (be : CatenaBackend M V)
    (grain size : Nat) (data count idx v : V) : M Unit := do
  let addr ← globalAddr be size data count idx
  if size == grain then be.ramStore addr v
  else
    for k in [0:size / grain] do
      let at_ ← if k == 0 then pure addr else do be.prim .add addr (← be.konst (k * grain).toUInt64)
      let part ← if k == 0 then pure v else be.prim (.lsr (8 * grain * k)) v v
      be.ramStore at_ (← be.prim .bitAnd part (← be.konst (cellMask grain)))

private def liftCM {M : Type → Type} [Monad M] [MonadExcept CatenaErr M] {α : Type} : CM α → M α
  | .ok a => pure a
  | .error e => throw e

/-- What a walk needs from the whole program. -/
private structure Ctx where
  defs : Std.HashMap String CatenaTerm
  grain : Nat

/-- Walk `term` on operands `args` of types `argObjs`, with results of types `outObjs`. -/
private partial def walkTerm {M : Type → Type} [Monad M] [MonadExcept CatenaErr M] {V : Type}
    [Inhabited V] (ctx : Ctx) (be : CatenaBackend M V)
    (name : String) (term : CatenaTerm) (args : List (Slot V)) (argObjs outObjs : List CatenaObj)
    (depth : Nat) : M (List (Slot V)) := do
  if depth ≥ MAX_INLINE_DEPTH then throw (.unsupported name "inline depth exceeded")
  if !term.quotientEmpty then throw (.graph s!"`{name}` is not quotiented")
  if args.length != term.sources.length then
    throw (.graph s!"`{name}` takes {term.sources.length} operands, given {args.length}")
  let objs ← liftCM (callTypes name term argObjs outObjs)
  let kinds ← liftCM (objs.mapM nodeKind)
  let nNodes := objs.size
  let mut val : Array (Option (Slot V)) := Array.replicate nNodes none
  let mut driven : Array Bool := Array.replicate nNodes false
  for (s, a) in term.sources.zip args do
    if driven.getD s true then throw (.graph s!"`{name}`: node {s} is driven twice")
    driven := driven.set! s true
    if a.kind != kinds.getD s .erased then
      throw (.graph s!"`{name}`: operand type mismatch at node {s}")
    val := val.set! s (some a)
  for ed in term.edges do
    for t in ed.targets do
      if driven.getD t true then throw (.graph s!"`{name}`: node {t} is driven twice")
      driven := driven.set! t true
  for n in [0:nNodes] do
    if !driven.getD n false && kinds.getD n .erased == .erased then
      val := val.set! n (some .erased)
  let edges := term.edges.toArray
  let mut consumers : Array (Array Nat) := Array.replicate nNodes #[]
  let mut missing : Array Nat := Array.replicate edges.size 0
  for h : e in [0:edges.size] do
    for s in edges[e].sources do
      if (val.getD s none).isNone then
        consumers := consumers.modify s (·.push e)
        missing := missing.modify e (· + 1)
  let mut round : Array Nat := (Array.range edges.size).filter fun e => missing.getD e 0 == 0
  let mut doneCount := 0
  while !round.isEmpty do
    let mut next : Array Nat := #[]
    for e in round do
      doneCount := doneCount + 1
      let ed := edges[e]!
      let ins := ed.sources.map fun s => (val.getD s none).getD .erased
      let inObjs := ed.sources.map fun s => objs.getD s .empty
      let edOuts := ed.targets.map fun t => objs.getD t .empty
      let outTys := ed.targets.map fun t => kinds.getD t .erased
      let outs ← evalEdgeOp ed.op ed.sourceSizes ins inObjs outTys edOuts
      if outs.length != ed.targets.length then
        throw (.graph s!"`{ed.op}` produced {outs.length} results for {ed.targets.length} targets")
      for (t, o) in ed.targets.zip outs do
        if o.kind != kinds.getD t .erased then
          throw (.graph s!"`{name}`: `{ed.op}` result type mismatch at node {t}")
        val := val.set! t (some o)
        for c in consumers.getD t #[] do
          missing := missing.modify c (· - 1)
          if missing.getD c 1 == 0 then next := next.push c
    round := next.qsort (· < ·)
  if doneCount != edges.size then
    throw (.graph s!"`{name}`: {edges.size - doneCount} operations never became ready (cycle or undriven operand)")
  term.targets.mapM fun t =>
    match val.getD t none with
    | some v => pure v
    | none => throw (.graph s!"`{name}`: output node {t} undriven")
where
  runArm (plan : ArmPlan V) (words : List V) : M (List V) := do
    let outs ← walkTerm ctx be plan.name plan.callee (rebindSlots plan.args words) plan.argObjs plan.outObjs
      (depth + 1)
    pure (flattenWords outs)
  evalEdgeOp (op : String) (sizes : List Nat) (ins : List (Slot V)) (inObjs : List CatenaObj)
      (outTys : List NodeKind) (outObjs : List CatenaObj) : M (List (Slot V)) := do
    let fill (vs : List (Rt × List V)) : M (List (Slot V)) := liftCM (fillResults op outTys vs)
    let scalar (i : Nat) : M V :=
      match ins[i]?.bind Slot.single with
      | some v => pure v
      | none => throw (.unsupported op "expected a scalar operand")
    let groups : M (Array (List (Slot V) × List CatenaObj)) := do
      let g ← liftCM (splitGroups op ins sizes)
      let o ← liftCM (splitGroups op inObjs sizes)
      pure (g.zip o).toArray
    match ← liftCM (classifyOp ctx.defs be.allowRamDeref op ins inObjs outTys outObjs) with
    | .call =>
      let some callee := ctx.defs.get? op | throw (.definition s!"`{op}` missing")
      walkTerm ctx be op callee ins inObjs outObjs (depth + 1)
    | .eval =>
      match ins.reverse with
      | .func target :: _ =>
        let flat := ((ins.zip inObjs).dropLast).filter fun (_, o) => !isUnitObj o
        evalEdgeOp target (List.replicate flat.length 1) (flat.map (·.1)) (flat.map (·.2)) outTys outObjs
      | _ => throw (.unsupported op "eval requires a statically known function reference")
    | .fnRef d => pure [.func d]
    | .ifElse guarded =>
      let g ← groups
      if g.size != (if guarded then 8 else 7) then throw (.unsupported op "invalid conditional operands")
      if guarded && (g.getD 7 ([], [])).1.any (fun s => s.kind != .erased) then
        throw (.unsupported op "guarded conditional permission must be erased")
      let [.val .bool [pred]] := (g.getD 0 ([], [])).1
        | throw (.unsupported op "the condition must be one bool")
      let data := ((g.getD 1 ([], [])).1 ++ (g.getD 6 ([], [])).1).filterMap Slot.runtime
      let arm (i : Nat) : CM (ArmPlan V) :=
        let (env, envO) := g.getD i ([], [])
        let (fn, fnO) := g.getD (i + 1) ([], [])
        planArm ctx.defs op env envO fn fnO fun _ => pure data
      let p0 ← liftCM (arm 2)
      let p1 ← liftCM (arm 4)
      if p0.results != p1.results then throw (.unsupported op "branch result types differ")
      let w0 := flattenWords p0.args
      let merged ← be.cond pred (w0 ++ flattenWords p1.args) fun k given =>
        if k == 0 then runArm p0 given else runArm p1 (given.drop w0.length)
      fill (unflattenResults p0.results merged)
    | .fold isU64 hasTrace =>
      let g ← groups
      if g.size != (if hasTrace then 6 else 5) then throw (.unsupported op "invalid fold operands")
      if hasTrace && (g.getD 5 ([], [])).1.any (fun s => s.kind != .erased) then
        throw (.unsupported op "fold trace must be erased")
      let idxRt := if isU64 then Rt.u64 else Rt.u32
      let [.val bRt [bound]] := (g.getD 0 ([], [])).1 | throw (.unsupported op "fold bound must be one scalar")
      if bRt != idxRt then throw (.unsupported op "fold bound type mismatch")
      let initial := ((g.getD 1 ([], [])).1 ++ (g.getD 4 ([], [])).1).filterMap Slot.runtime
      let stateRts := initial.map (·.1)
      let env := g.getD 2 ([], [])
      let fn := g.getD 3 ([], [])
      -- The index is a placeholder here; `loop` supplies it.
      let plan ← liftCM (planArm ctx.defs op env.1 env.2 fn.1 fn.2 fun _ => pure ((idxRt, [bound]) :: initial))
      if plan.results != stateRts then throw (.unsupported op "fold state types changed")
      let state := initial.flatMap (·.2)
      let words := flattenWords plan.args
      let fixed := words.take (words.length - 1 - state.length)
      let final ← be.loop bound fixed state fun fixed i state => runArm plan (fixed ++ i :: state)
      fill (unflattenResults stateRts final)
    | .launch =>
      -- Threads run one after another, blocks and threads in row-major order. This is one of the
      -- interleavings of a launch without barriers; for a kernel without data races they all agree.
      let g ← groups
      let [(grid, _), (env, envO), (fn, fnO)] := g.toList
        | throw (.unsupported op "invalid launch operands")
      let [.val .grid [bx, bY, tx, ty]] := grid | throw (.unsupported op "expected a grid")
      let z ← be.konst 0
      let position (dims : List V) (bix biy tix tiy : V) (r : Rt) : CM (Rt × List V) :=
        match r with
        | .block => pure (r, dims ++ [bix, biy, z])
        | .thread => pure (r, dims ++ [bix, biy, z, tix, tiy, z])
        | _ => throw (.unsupported op "kernel input must contain only block/thread data and proofs")
      let dims := [bx, bY, tx, ty]
      let plan ← liftCM (planArm ctx.defs op env envO fn fnO fun rts => rts.mapM (position dims z z z z))
      let caps := flattenWords (env.zip envO |>.filterMap fun (s, o) => if isUnitObj o then none else some s)
      let kinds := (plan.args.drop (env.zip envO |>.filter fun (_, o) => !isUnitObj o).length).filterMap Slot.rt
      let _ ← be.loop bY (dims ++ caps) [] fun f1 biy _ =>
        be.loop (f1[0]!) (biy :: f1) [] fun f2 bix _ =>
          be.loop (f2[4]!) (bix :: f2) [] fun f3 tiy _ =>
            be.loop (f3[4]!) (tiy :: f3) [] fun f4 tix _ => do
              -- f4 = tiy :: bix :: biy :: bx :: bY :: tx :: ty :: caps
              let zero ← be.konst 0
              let d := (f4.drop 3).take 4
              let [tiy, bix, biy] := f4.take 3 | throw (.graph "launch indices")
              let place := kinds.flatMap fun
                | .block => d ++ [bix, biy, zero]
                | _ => d ++ [bix, biy, zero, tix, tiy, zero]
              discard <| runArm plan (f4.drop 7 ++ place)
              pure []
      fill []
    | .constVal rt c => fill [(rt, [← be.konst c])]
    | .erased => pure (List.replicate outTys.length .erased)
    | .assertNz i =>
      be.assertNz (← scalar i)
      pure (List.replicate outTys.length .erased)
    | .forward k =>
      let erased := List.replicate outTys.length Slot.erased
      match k, erased with
      | some i, _ :: rest => pure (ins.getD i .erased :: rest)
      | _, _ => pure erased
    | .retype k rt => fill [(rt, [← scalar k])]
    | .prefix_ ks =>
      let mapped := ks.map fun i => ins.getD i .erased
      pure (mapped ++ List.replicate (outTys.length - mapped.length) .erased)
    | .unary p x rt =>
      let v ← scalar x
      fill [(rt, [← be.prim p v v])]
    | .prim p x y rt => fill [(rt, [← be.prim p (← scalar x) (← scalar y)])]
    | .structOp sop => evalStructOp be op sop ins outTys
    | .globalRead =>
      -- `global_read` also takes the thread, which carries only the permission to read.
      match (ins.filterMap Slot.runtime).filter (·.1 != .thread) with
      | [(.global size _, [data, count, _]), (.u64, [idx])] =>
        let rt ← liftCM (singleRtOut op outTys)
        if rt.elemLayout.map (·.1) != some size then throw (.unsupported op "element type mismatch")
        fill [(rt, [← globalRead be ctx.grain size data count idx])]
      | _ => throw (.unsupported op "invalid read operands")
    | .globalWrite =>
      match (ins.filterMap Slot.runtime).filter (·.1 != .thread) with
      | [(.global size _, [data, count, _]), (.u64, [idx]), (rt, [v])] =>
        if rt.elemLayout.map (·.1) != some size then throw (.unsupported op "element type mismatch")
        globalWrite be ctx.grain size data count idx v
        fill []
      | _ => throw (.unsupported op "invalid write operands")

private def normalizeInput {M : Type → Type} [Monad M] {V : Type}
    (be : CatenaBackend M V) (rt : Rt) (w : V) : M V :=
  match rt with
  | .bool => do be.prim .notEqual w (← be.konst 0)
  | .u32 | .f32 | .bf16x2 => do be.prim .bitAnd w (← be.konst 0xFFFFFFFF)
  | .bf16 => do be.prim .bitAnd w (← be.konst 0xFFFF)
  | _ => pure w

private def bindKernelInputs {M : Type → Type} [Monad M] [MonadExcept CatenaErr M] {V : Type}
    (be : CatenaBackend M V) (tys : List (Option Rt)) (rawWords : List V) : M (List (Slot V)) := do
  let mut rem := rawWords
  let mut out : Array (Slot V) := #[]
  for t in tys do
    match t with
    | some rt =>
      let ws := rem.take rt.wordCount
      if ws.length != rt.wordCount then throw (.graph "missing kernel input word")
      rem := rem.drop rt.wordCount
      out := out.push (.val rt (← ws.mapM (normalizeInput be rt)))
    | none => out := out.push .erased
  pure out.toList

private def runtimeOutputs {V : Type} (defName : String) (outs : List (Slot V)) : CM (List V) := do
  if outs.any fun | .func _ => true | _ => false then
    throw (.unsupported defName "function-valued kernel result")
  pure (flattenWords outs)

private def CALL_SITE_ONLY : List String := ["stdlib.", "core.", "partial.", "catena.", "closure."]

private def entryName (defName : String) : String :=
  if defName == "evaluate" || CALL_SITE_ONLY.any (fun p => defName.startsWith p) then
    s!"dsig.entry.{defName}"
  else defName

/-- A kernel ready to walk: its context, term, and the runtime types of its inputs. -/
private structure Kernel where
  ctx : Ctx
  name : String
  term : CatenaTerm
  tys : List (Option Rt)

private def Kernel.words (k : Kernel) : Nat := (k.tys.map fun t => (t.map Rt.wordCount).getD 0).sum

private def lookupKernel (prog : CatenaProg) (defName : String) : CM Kernel := do
  let defs : Std.HashMap String CatenaTerm := prog.defs.foldl (fun m (k, v) => m.insert k v) {}
  let some term := defs.get? defName
    | throw (.definition s!"`{defName}` was not compiled")
  if !prog.loweredEntries.contains (entryName defName) then
    throw (.definition s!"upstream code generation did not lower `{defName}` from an entry point")
  let tys ← term.sources.mapM fun s => do
    match ← nodeKind (term.nodes.getD s .empty) with
    | .rt r => pure (some r)
    | .erased => pure none
    | .func => throw (.unsupported defName "function-valued kernel input")
  pure { ctx := { defs, grain := 8 }, name := defName, term, tys }

private def Kernel.run {M : Type → Type} [Monad M] [MonadExcept CatenaErr M] {V : Type} [Inhabited V]
    (k : Kernel) (be : CatenaBackend M V) (words : List V) : M (List V) := do
  let args ← bindKernelInputs be k.tys words
  let objs := k.term.nodes.toArray
  let outs ← walkTerm k.ctx be k.name k.term args (k.term.sources.map (objs.getD · .empty))
    (k.term.targets.map (objs.getD · .empty)) 0
  liftCM (runtimeOutputs k.name outs)

/-- `k` with cells of the smallest element its memory operations touch, 8 bytes if it has none. -/
private def Kernel.withGrain (k : Kernel) : CM Kernel := do
  let (_, grain) ← (k.run sizeBackend (List.replicate k.words ())).run 8
  pure { k with ctx := { k.ctx with grain } }

/-- The `WRegion` before simplification, for backends which optimize each candidate themselves. With
`allowRamDeref`, `unsafe.launch`, `global_read` and `global_write` are lowered, reads and writes to
`ramLoad` and `ramStore`; without it they are refused. -/
def lowerCatenaProgRaw (prog : CatenaProg) (defName : String)
    (allowRamDeref : Bool := true) : CM WRegion := do
  let k ← lookupKernel prog defName
  let k ← if allowRamDeref then k.withGrain else pure k
  let (reg, _) ← (wbRegion k.words (k.run (wregionBackend allowRamDeref) ((List.range k.words).map .inp))).run' {}
  pure reg

/-- The compiled definition after word-level optimization. -/
def lowerCatenaProgToWRegion (prog : CatenaProg) (defName : String)
    (allowRamDeref : Bool := true) : CM WRegion :=
  (lowerCatenaProgRaw prog defName allowRamDeref).map Opt.optimize

/-- The `Weld.Region` of the compiled definition `defName`, which must not touch memory. -/
def lowerCatenaProgToWeldRegion (prog : CatenaProg) (defName : String) : CM Region := do
  let wr ← lowerCatenaProgToWRegion prog defName (allowRamDeref := false)
  match wregionToWeldRegion wr with
  | .ok r =>
    match r.check with
    | .ok () => pure r
    | .error msg => throw (.graph msg)
  | .error msg => throw (.unsupported defName msg)

/-- Evaluate the compiled definition `defName` with C and IEEE-754 arithmetic, on memory `mem`. The
tests compare the lowered regions with this. -/
def evalCatenaProgMem (prog : CatenaProg) (defName : String) (inputs : List UInt64) (mem : CellMem)
    (allowRamDeref : Bool := true) : CM (List UInt64 × CellMem) := do
  let k ← lookupKernel prog defName
  if inputs.length != k.words then
    throw (.graph s!"`{defName}` takes {k.words} runtime input words, given {inputs.length}")
  let k ← if allowRamDeref then k.withGrain else pure k
  (k.run (evalBackend allowRamDeref) inputs).run mem

/-- `evalCatenaProgMem` for a definition that does not touch memory. -/
def evalCatenaProgWords (prog : CatenaProg) (defName : String) (inputs : List UInt64) : CM (List UInt64) :=
  (evalCatenaProgMem prog defName inputs {} (allowRamDeref := false)).map (·.1)

end Dsig.Compiler.CatenaLower
