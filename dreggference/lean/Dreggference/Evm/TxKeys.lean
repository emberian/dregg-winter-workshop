-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Census
import Dreggference.Evm.LowerCost
import Dreggference.Evm.SlabSolve
import Dreggference.Evm.CallTreeGas

/-!
# The frames of a recorded transaction as path templates, linked through their call records

For each frame of a recorded transaction that runs code, `keyFrame` computes what a prover and a
receiver compute: the frame's shape from its own run (`Shape.ofRuns`, with the branch directions
the run takes), the plan and the key circuit `pathKey` (`PathKey`), the public words read in the
run's environment and the witness solved from them, and whether the witness satisfies every row.
It also checks, by evaluation on the recorded run, what `KeyHyp` and `keyStmt` ask of the frame:
the plan's definitions are ordered (`defsOrdered`) and hold in the run's environment.

`linkedRes` is `CallTree.res` for the recorded frames, computed: the frame's path tree read with
each child's settled result taken from the child frame's own linked result, where the child's
statement applies to the child's running frame as the parent's tree computes it (`keyStmt`: the
child runs the keyed code from its first instruction and its atoms and entry reads are its
published words in that frame's environment). `recordChecks` compares, for every call the parent's
path makes, the call record words the parent computes with the child's: the call data the parent's
tree writes as input, the child's recipient, value and gas, and the status word and return data
the parent observes with the child's settled result.
-/

namespace Dreggference.Evm.TxKeys
open Jaune Recording Sym Census
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl

/-- The branch directions the run in `env` takes through `t`. -/
def dirsOf (env : Env) : Tree → List Bool
  | .charge _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .eff _ _ _ k | .guard _ _ k
  | .call _ _ _ _ _ _ k | .extcopy _ _ _ k => dirsOf env k
  | .branch c nz z => if c.eval env = 0 then false :: dirsOf env z else true :: dirsOf env nz
  | _ => []

/-- A 256-bit word as four little-endian 64-bit limbs. -/
def limbs64 (n : Nat) : List (BitVec 64) := (List.range 4).map fun i => BitVec.ofNat 64 (n / 2 ^ (64 * i))

/-- An entry memory record's address in `env`: its base's value, or zero, plus its displacement. -/
def memAddr (env : Env) (bo : Option Expr) (d : Nat) : Nat := (bo.elim 0 fun e => (e.eval env).toNat) + d

/-- The public words of the path circuit of `P` for the run in `env`: the atoms, the record keys,
the words there at entry, the outputs, the record writes, the call data record bases and the call
data words there, the memory records' addresses and words, and the range requests' offsets, lengths
and answers (Keccak-256 of the memory over the range), each read in `env`. -/
def pubWords (P : PathSpec) (env : Env) : List Nat :=
  let ev := fun e : Expr => (e.eval env).toNat
  let keys := P.plan.loads.map ev
  P.plan.base.map ev ++ keys ++ keys.map (fun k => (env.store (Nat.toU256 k)).toNat) ++ P.outs.map ev ++
    P.fins.map ev ++ P.plan.cds.map (fun (b, _) => ev b) ++ P.plan.cds.map (fun (b, o) => ev (.arg b o)) ++
    P.plan.mems.map (fun (_, bo, d) => memAddr env bo d) ++
    P.plan.mems.map (fun (h, bo, d) => (memWord env h (memAddr env bo d)).toNat) ++
    P.plan.reqs.map (fun (_, x, _) => ev x) ++ P.plan.reqs.map (fun (_, _, l) => ev l) ++
    P.plan.reqs.map (fun (h, x, l) => (Bytes.keccak (memBytes env h (ev x) (ev l))).toNat)

/-- The environment `keyStmt` reads a frame's path tree in, for a running frame `cr`: `Env.withDefs`
of the frame's context, entry storage, observations and return data, each definition's value
computed once into a table (for ordered definitions, `defsOrdered`, the same function; the closures
`Env.withDefs` nests would evaluate a definition again at every read). -/
def frameEnv (P : PathSpec) (cr : Frame.Running) (obs : Nat → U256) (rd : Nat → Bytes) : Env :=
  let base : Env := { ctx := cr.context, store := storeOf cr.context cr.state, obs, rd }
  let tbl : Std.HashMap Nat U256 := P.defs.foldl (fun m (i, e) =>
    m.insert i (e.eval { base with obs := fun j => m.getD j (obs j) })) {}
  { base with obs := fun j => tbl.getD j (obs j) }

/-- `KeyHyp` of a plan's spec, the words and an environment, decided: the definitions hold, the
atoms are the words, the entry reads are the words, the memory records and the range requests'
answers are the memory's. -/
def keyWordsB (alignedOnly : Bool) (P : PathSpec) (pubV : List (BitVec 64)) (env : Env) : Bool :=
  (P.defs.all fun (i, e) => env.obs i == e.eval env) &&
  ((List.range P.plan.base.length).all fun j =>
    match P.plan.base[j]? with
    | some e => pubNat pubV j == (e.eval env).toNat
    | none => true) &&
  ((List.range P.nl).all fun j =>
    (env.store (Nat.toU256 (pubNat pubV (P.nb + j)))).toNat == pubNat pubV (P.nb + P.nl + j)) &&
  ((List.range P.nc).all fun j =>
    match P.plan.cds[j]? with
    | some (_, o) => (Bytes.toU256 (env.ctx.calldata.sliceD (pubNat pubV (P.ncb + j) + o) 32 0)).toNat ==
        pubNat pubV (P.ncb + P.nc + j)
    | none => true) &&
  ((List.range P.nm).all fun j =>
    match P.plan.mems[j]? with
    | some (h, _, _) =>
      (alignedOnly && decide (pubNat pubV (P.nmb + j) % 32 ≠ 0)) ||
        (memWord env h (pubNat pubV (P.nmb + j))).toNat == pubNat pubV (P.nmb + P.nm + j)
    | none => true) &&
  ((List.range P.nr).all fun j =>
    match P.plan.reqs[j]? with
    | some (h, _, _) =>
      (Bytes.keccak (memBytes env h (pubNat pubV (P.nrb + j)) (pubNat pubV (P.nrb + P.nr + j)))).toNat ==
        pubNat pubV (P.nrb + 2 * P.nr + j)
    | none => true)

/-- The replay diagnostic compares even the records the aligned reader skips. -/
def keyHypB (P : PathSpec) (pubV : List (BitVec 64)) (env : Env) : Bool :=
  keyWordsB false P pubV env

/-- The recorded path comparisons discharge every indexed obligation,
including the range requests and the aligned subset of the memory reads. -/
theorem keyWordsB_sound {alignedOnly : Bool} {P : PathSpec} {pubV : List (BitVec 64)} {env : Env}
    (h : keyWordsB alignedOnly P pubV env = true) : KeyHyp P pubV env := by
  simp only [keyWordsB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hd, ha⟩, hr⟩, hc⟩, hm⟩, hq⟩ := h
  refine ⟨fun i e he => ?_, fun j e hj => ?_, fun j hj => ?_, fun j b o hj => ?_,
    fun j m b d hj align => ?_, fun j m x l hj => ?_⟩
  · simpa using hd (i, e) he
  · simpa [hj] using ha j (List.getElem?_eq_some_iff.mp hj).1
  · simpa using hr j hj
  · simpa [hj] using hc j (List.getElem?_eq_some_iff.mp hj).1
  · simpa [hj, align] using hm j (List.getElem?_eq_some_iff.mp hj).1
  · simpa [hj] using hq j (List.getElem?_eq_some_iff.mp hj).1

theorem keyHypB_sound {P : PathSpec} {pubV : List (BitVec 64)} {env : Env}
    (h : keyHypB P pubV env = true) : KeyHyp P pubV env :=
  keyWordsB_sound (alignedOnly := false) h

/-! ### A computable reader for a forest of path keys

`keyStmt` quantifies over positions in finite lists. Read those positions
directly. Only aligned memory reads occur in its hypothesis, whereas the
recording diagnostic also compares the unused unaligned records. -/

theorem pathWords_complete {P : PathSpec} {pubV : List (BitVec 64)} {env : Env}
    (h : KeyHyp P pubV env) : keyWordsB true P pubV env = true := by
  simp only [keyWordsB, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨i, e⟩ he
    exact beq_iff_eq.mpr (h.defs i e he)
  · intro j _
    cases he : P.plan.base[j]? with
    | none => rfl
    | some e => exact beq_iff_eq.mpr (h.atoms j e he)
  · exact fun j hj => beq_iff_eq.mpr (h.reads j hj)
  · intro j _
    cases he : P.plan.cds[j]? with
    | none => rfl
    | some x =>
      obtain ⟨b, o⟩ := x
      exact beq_iff_eq.mpr (h.cds j b o he)
  · intro j _
    cases he : P.plan.mems[j]? with
    | none => rfl
    | some x =>
      obtain ⟨m, b, d⟩ := x
      by_cases ha : pubNat pubV (P.nmb + j) % 32 = 0
      · simp [ha, h.mems j m b d he ha]
      · simp [ha]
  · intro j _
    cases he : P.plan.reqs[j]? with
    | none => rfl
    | some x =>
      obtain ⟨m, b, d⟩ := x
      exact beq_iff_eq.mpr (h.reqs j m b d he)

private theorem empty_iff_size (m : Memory) : m.size = 0 ↔ m = .empty := by
  constructor
  · obtain ⟨data, n, wf⟩ := m
    change n = 0 → _
    intro e
    subst n
    have hd : data = #[] := Array.size_eq_zero_iff.mp (by omega)
    subst data
    rfl
  · rintro rfl
    rfl

/-- Resolve a path frame from its code, shape and public inputs. The
storage comparison covers all keys in `keyLoads`, including the loads of
definitions and records that do not occur in the final tree. -/
def readPath (k : KeyFrame) (sh : Shape) (pubIo : List (BitVec 64)) (cr : Frame.Running) :
    Option (Tree × Env) :=
  match pathPlan k.feats k.code sh with
  | none => none
  | some p =>
    let env := Env.withDefs { ctx := cr.context, store := recStore p.spec pubIo, obs := k.obs, rd := k.rd }
      p.spec.defs
    if cr.pc = 0 ∧ cr.state.machine.stack = [] ∧ cr.state.machine.memory.size = 0 ∧
        cr.context.code = k.code ∧ (∀ f ∈ k.feats, f.get cr.context.block.rules.opcodes = true) ∧
        keyWordsB true p.spec pubIo env = true ∧
        (∀ v ∈ keyLoads p.spec p.path pubIo env, storeOf cr.context cr.state v = env.store v) then
      some (p.path, env)
    else none

theorem readPath_eq (k : KeyFrame) (sh : Shape) (pubIo : List (BitVec 64)) :
    readPath k sh pubIo = keyStmt k.feats k.code sh pubIo k.obs k.rd := by
  funext cr
  have keys : ∀ p pub env, keyWordsB true p pub env = true ↔ KeyHyp p pub env :=
    fun _ _ _ => ⟨keyWordsB_sound, pathWords_complete⟩
  unfold readPath keyStmt
  cases pathPlan k.feats k.code sh with
  | none => rfl
  | some p =>
    dsimp only
    split
    · rename_i h
      rw [ite_eq_left (by simpa only [keys, empty_iff_size, StoreAt] using h)]
    · rename_i h
      rw [ite_eq_right (by simpa only [keys, empty_iff_size, StoreAt] using h)]

/-- A frame reader and the two lookups its parent needs. -/
structure ReadFrame where
  stmt : Frame.Running → Option (Tree × Env)
  call : CallTree
  check : Frame.Running → Bool

structure ReadKids where
  calls : List CallTree
  lastAt : Nat → Frame.Running → Option FrameEnd
  checkAt : Nat → Frame.Running → Bool

private def buildReader (k : KeyFrame) (stmt : Frame.Running → Option (Tree × Env)) (ks : ReadKids) :
    ReadFrame :=
  ⟨stmt, .node k.call stmt ks.calls,
    checkFrame k stmt ks.calls ks.lastAt ks.checkAt⟩

private def prependReader (k : KeyTree) (f : ReadFrame) (fs : ReadKids) : ReadKids :=
  ⟨f.call :: fs.calls, fun i cr => if k.call = i then
      (if (f.stmt cr).isSome then some k.gw.fend else none) else fs.lastAt i cr,
    fun i cr => if k.call = i then f.check cr else fs.checkAt i cr⟩

mutual
/-- Specialize the general receiver to whole-path keys. A segmented key
requires the separate memory-table route, so report it as unsupported. -/
def pathReader : KeyTree → Option ReadFrame
  | .node k kids =>
    match k.key with
    | .segs _ => none
    | .path sh io =>
      (pathReaders kids).map (buildReader k (fun cr =>
        if cr.state.machine.gasLeft = k.gw.gauge0.gas ∧ cr.state.substate.refund = k.gw.gauge0.refund then
          (readPath k sh io cr).map fun p => (p.1, { p.2 with gas := k.gw.gas })
        else none))
def pathReaders : List KeyTree → Option ReadKids
  | [] => some ⟨[], fun _ _ => none, fun _ _ => false⟩
  | k :: ks => (pathReader k).bind fun f => (pathReaders ks).map (prependReader k f)
end

mutual
theorem pathReader_eq : ∀ (T : KeyTree) {f : ReadFrame}, pathReader T = some f →
    f = ⟨T.stmt, T.toCall, T.checkLinks⟩
  | .node k kids, f, h => by
    simp only [pathReader] at h
    cases hk : k.key with
    | segs _ => rw [hk] at h; cases h
    | path sh io =>
      rw [hk] at h
      obtain ⟨fs, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [pathReaders_eq kids hs, readPath_eq]
      have hcheck : (KeyTree.node k kids).checkLinks =
          checkFrame k k.stmt (KeyTree.toCalls kids) (KeyTree.endAt kids) (KeyTree.checkAt kids) := by
        funext cr
        rw [KeyTree.checkLinks]
      rw [hcheck]
      simp only [buildReader, KeyTree.stmt, KeyTree.toCall]
      delta KeyFrame.stmt
      rw [hk]
theorem pathReaders_eq : ∀ (ks : List KeyTree) {fs : ReadKids}, pathReaders ks = some fs →
    fs = ⟨KeyTree.toCalls ks, KeyTree.endAt ks, KeyTree.checkAt ks⟩
  | [], fs, h => by
    simp only [pathReaders, Option.some.injEq] at h
    subst fs
    rfl
  | k :: ks, fs, h => by
    simp only [pathReaders] at h
    obtain ⟨f, hf, hm⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨gs, hg, rfl⟩ := Option.map_eq_some_iff.mp hm
    rw [pathReader_eq k hf, pathReaders_eq ks hg]
    rfl
end

def checkPaths (T : KeyTree) (cr : Frame.Running) : Bool :=
  match pathReader T with
  | none => false
  | some f => f.check cr

theorem checkPaths_sound {T : KeyTree} {cr : Frame.Running} (h : checkPaths T cr = true) :
    T.stmt cr ≠ none ∧ T.Linked cr := by
  unfold checkPaths at h
  split at h
  · cases h
  · rename_i f hf
    rw [pathReader_eq T hf] at h
    exact T.checkLinks_sound cr h

open BlockLog StateTrie in
/-- An executable check of the whole path forest supplies the links.
Access and warmth replay and the finite code comparison remain explicit. -/
theorem checked_paths_run {Q : List Dreggference.Finality.History.Raw} (nb : ¬ Clash Q)
    (h0 : ([] : Dreggference.Finality.History.Raw) ∈ Q) {T : KeyTree} (hacc : T.Accepted)
    {cr : Frame.Running} {evs : List BlockLog.Acc} {g : BlockLog.Key → BlockLog.Val} {w' : BlockLog.Key → Bool}
    (hp : Priced cr.context.block.rules) (ok : checkPaths T cr = true)
    (ha : T.acc cr = some evs) (hs : BlockLog.Acc.steps (view cr.state.world.state) evs = some g)
    (hw : BlockLog.Acc.wsteps (warmOf cr.state.substate) evs = some w') (hq : ∀ x ∈ T.codes cr, x ∈ Q) :
    ∃ r, T.toCall.res cr = some r ∧ Res.of (Frame.run cr) = r ∧
      (∀ out s, r = .finished out s → view s.world.state = g ∧ warmOf s.substate = w') ∧ T.gw.fend.Res r :=
  keyTree_acc_run nb h0 T hacc cr hp (checkPaths_sound ok).2 ha hs hw hq

#assert_std_axioms checkPaths_sound checked_paths_run

/-- One frame as a path template. -/
structure KeyRes where
  frame : Nat
  depth : Nat
  codeHash : Nat
  bytes : ByteArray
  shape : Shape
  plan : Option PathPlan
  /-- The environment of the recorded run (`stretchEnv` at the frame's entry). -/
  env : Env
  pubV : List (BitVec 64) := []
  numWords : Nat := 0
  andRows : Nat := 0
  mulRows : Nat := 0
  /-- The linear terms of the AND rows (`Dsig.Cost.Circuit.rowTerms`). -/
  terms : Nat := 0
  pubWords : Nat := 0
  perms : Nat := 0
  /-- Keccak-f calls of the key (`keyOf`: its permutations as calls). -/
  calls : Nat := 0
  /-- `defsOrdered` of the plan, and `KeyHyp` in the run's environment. -/
  ordered : Bool := false
  hyp : Bool := false
  /-- The witness solved from the public words satisfies every row (when solved). -/
  sat : Option Bool := none
  /-- The first row the witness fails, when it fails. -/
  failure : String := ""
  /-- The operations the lowering does not cover on this path (`SharedCost.missing`). -/
  missing : List (String × Nat) := []
  instrs : Nat := 0
  gas : Nat := 0

/-- Sums over frames. -/
structure Sums where
  numWords : Nat := 0
  andRows : Nat := 0
  mulRows : Nat := 0
  pubWords : Nat := 0
  perms : Nat := 0
  gas : Nat := 0
  instrs : Nat := 0
  shapeWords : Nat := 0

def Sums.add (a : Sums) (k : KeyRes) : Sums :=
  { numWords := a.numWords + k.numWords
    andRows := a.andRows + k.andRows
    mulRows := a.mulRows + k.mulRows
    pubWords := a.pubWords + k.pubWords
    perms := a.perms + k.perms
    gas := a.gas + k.gas
    instrs := a.instrs + k.instrs
    shapeWords := a.shapeWords + k.shape.words.length }

/-- The instructions whose trace needs a word, and how many of them hold an expression (a guard):
the guards of a tree that are not shared-subterm definitions. -/
def guardsOf : Tree → Nat → Nat
  | .charge _ k, n | .sload _ k, n | .sstore _ _ k, n | .log _ _ k, n | .eff _ _ _ k, n
  | .call _ _ _ _ _ _ k, n | .extcopy _ _ _ k, n => guardsOf k n
  | .guard c d k, n =>
    match c, d with
    | .op2 .eq (.obs _) _, true => guardsOf k n
    | _, _ => guardsOf k (n + 1)
  | .branch _ nz z, n => guardsOf z (guardsOf nz n)
  | _, n => n

/-- The frame's shape, plan and public words; with `solve`, also its key circuit, row counts and witness. -/
def keyFrame (feats : List Feature) (fr : FrameRec) (solve : Bool) : IO KeyRes := do
  let code := fr.ctx.code
  let some r0 := fr.runs[0]? | throw (IO.userError s!"frame {fr.frame}: no run")
  let env := stretchEnv fr 0 r0
  let sh0 := Shape.ofRuns fr.runs []
  let c := codeTable code
  let base : KeyRes :=
    { frame := fr.frame
      depth := fr.depth
      codeHash := keccakNat code
      bytes := code
      shape := sh0
      plan := none
      env := env
      instrs := fr.runs.size
      gas := fr.instrGas.foldl (· + ·) 0 }
  match trace (keyCfg feats code) c.getOp c.jumpOk sh0.steps sh0.fuel .entry with
  | .error _ => return base
  | .ok t0 =>
    let sh := { sh0 with dirs := dirsOf env t0 }
    match pathPlan feats code sh with
    | none => return { base with shape := sh }
    | some p =>
      let P := p.spec
      let pubV := (pubWords P env).flatMap limbs64
      -- without a witness to solve, the statement's words are all a check reads: no circuit is lowered
      if !solve then
        return { base with shape := sh, plan := some p, pubV := pubV, ordered := defsOrdered P.defs,
                           hyp := keyHypB P pubV env }
      let r := (lowerPathH P).run SlabSt.empty
      let cc := r.2.toCircuit
      let sc := sharedCost (P.defs.map Prod.snd ++ P.conds.map Prod.fst ++ P.outs)
      -- the key the receiver computes (`pathKey`): the circuit with its permutations as calls,
      -- linearly eliminated (`keyOfWith_fst`)
      let some (kc, kmap) := keyOfWith cc
        | return { base with shape := sh, plan := some p, sat := some false, failure := "keyOf: the Keccak-f lift refused" }
      let kr : KeyRes :=
        { base with
          shape := sh
          plan := some p
          pubV := pubV
          numWords := kc.base.numWords
          andRows := kc.base.andRows.length
          mulRows := kc.base.mulRows.length
          terms := kc.base.andRows.foldl (fun a r => a + r.a.terms.length + r.b.terms.length + r.c.terms.length) 0
          pubWords := kc.base.pubIoWords.length
          perms := sc.perms
          calls := (kc.calls.map (·.instances)).sum
          ordered := defsOrdered P.defs
          hyp := keyHypB P pubV env
          missing := sc.missing }
      match SlabSolve.solve cc r.1.2 (cc.pubIoWords.zip pubV) with
      | .error e => return { kr with sat := some false, failure := s!"solve: {e}" }
      | .ok wit =>
        let wf := fun i => wit.getD i 0#64
        if !SlabSolve.checkB cc pubV wf then
          return { kr with sat := some false, failure := SlabSolve.firstFailure cc pubV wf }
        -- the prover's witness of the key: the row circuit's witness read through the key's map
        let wk := fun k => wf (kmap k)
        if SlabSolve.checkB kc.base pubV wk && callsOkB kc wk then return { kr with sat := some true }
        else return { kr with sat := some false, failure := s!"the key: {SlabSolve.firstFailure kc.base pubV wk}" }

/-- The frames of the transaction whose parent is `fr`, with the instruction that opened them. -/
def kidsOf (frames : Array FrameRec) (fr : FrameRec) : Array FrameRec :=
  frames.filter fun k => (k.parent.map (·.1)) == some fr.frame

/-- Every call node of a path tree, in order, with the environment's words. -/
def callNodes : Tree → List (MessageOp × List Expr × Data × Nat)
  | .charge _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .eff _ _ _ k | .guard _ _ k
  | .extcopy _ _ _ k => callNodes k
  | .call op args _ input i _ k => (op, args, input, i) :: callNodes k
  | .branch _ nz z => callNodes nz ++ callNodes z
  | _ => []

/-- The call record words a parent computes for each child it opens, against the child's: the
input the parent's tree writes is the child's call data (for a creation, its init code), the
address argument is the child's code address, the value argument is the child's value, the status
word and return data the parent observes are the child's settled result's. Returns the number of
records compared and the mismatches. -/
def recordChecks (frames : Array FrameRec) (fr : FrameRec) (k : KeyRes) : Nat × List String := Id.run do
  let some p := k.plan | return (0, ["no plan"])
  let env := k.env
  let mut n := 0
  let mut bad : List String := []
  for (op, args, input, i) in callNodes p.path do
    let vs := args.map (·.eval env)
    let kid := frames.find? fun c => c.parent == some (fr.frame, i)
    match kid with
    | none => bad := s!"call at {i}: no child frame" :: bad
    | some c =>
      n := n + 1
      let isCreate := (createArity op).isSome
      let inBytes := input.bytes env
      if isCreate then
        if inBytes != c.ctx.code.data.toList then bad := s!"call at {i}: init code" :: bad
      else
        if inBytes != c.ctx.calldata then bad := s!"call at {i}: call data" :: bad
        if (vs.getD 1 0).toNat % 2 ^ 160 != (c.codeAddress.toU256).toNat then
          bad := s!"call at {i}: address" :: bad
        match op with
        | .call | .callcode =>
          if vs.getD 2 0 != c.ctx.value then bad := s!"call at {i}: value" :: bad
        | _ => pure ()
      -- the status word and return data the parent's environment holds are the run's after the call
      let after := (fr.runs[i + 1]?)
      match after with
      | some r' =>
        if r'.state.machine.stack.head? != some (env.obs i) then bad := s!"call at {i}: status" :: bad
        if !isCreate && r'.state.machine.returnData != env.rd i then bad := s!"call at {i}: return data" :: bad
      | none => bad := s!"call at {i}: no state after" :: bad
  return (n, bad.reverse)


/-! ## A frame's gas, checked against Jaune's run

`gasWordsRun` reads a frame's gas words (`Sym.GasWords`) off Jaune's run node by node, as
`SymMeter.Tree.GasMatch` says they must be: the cold bit of each observed account, a call's account
words, entry failure, its child's gas left and refund, and the recipient's warmth and storage after
it. `gasCheck` then runs the meter (`SymGas.Tree.meter`) from the frame's entry gauge in the
environment carrying those words and compares it with Jaune's run of the frame: the gas left and
refund counter of a finish, the gas left of a revert, `none` for a halt, and the path's kind
(`Tree.kind`). This is what `FrameGas.Meters` asks of a frame, evaluated on a recorded one. -/

/-- A function with one point set. -/
def setAt {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun j => if j = i then v else f j

/-- Jaune's settled result of a child: at entry, or its run settled. -/
def realSub (child : Frame) : Option (Except Fault Frame.Result) :=
  match enter child with
  | .done r => some r
  | .run cr => some ((FastRun.runFrame (m := Id) (fun _ => pure ()) child.message cr ⟨"", 0, 1⟩ 1).value >>= settle child)

/-- The words a call instruction's price reads, on the state it runs on. -/
def callWordsRun (env : Env) (vs : List U256) (i : Nat) (e : Frame.State) (w : GasWords) : GasWords :=
  let a := (vs.getD 1 0).toAddress
  { w with
    cold := setAt w.cold i (decide (a ∉ e.substate.accessedAddresses))
    dcold := setAt w.dcold i (if env.ctx.block.rules.delegationEnabled then
      (getDelegatedCodeAddress (e.world.state.get a).code).map
        (fun d => decide (d ∉ e.substate.accessedAddresses.insert a)) else none)
    empty := setAt w.empty i (e.world.state.get a).isEmpty }

/-- The words after a call: the recipient's warm keys and storage on the state the caller goes on
with. -/
def afterWordsRun (env : Env) (i : Nat) (s : Frame.State) (w : GasWords) : GasWords :=
  { w with warm := setAt w.warm i (gaugeOf env.ctx s).warm, cur := setAt w.cur i (gaugeOf env.ctx s).cur }

/-- A call's outcome on the gas words, then the rest of the frame from the state it goes on with. -/
def callOutRun (sub : Nat → Frame → Option (Except Fault Frame.Result)) (env : Env) (i : Nat)
    (go : Frame.State → GasWords → GasWords) (o : MessageOp.Outcome) (w : GasWords) : GasWords :=
  match o with
  | .done (.error _) => w
  | .done (.ok s) =>
    go (strip s) (afterWordsRun env i (strip s) { w with fail := setAt w.fail i true, cref := setAt w.cref i 0 })
  | .spawn child p =>
    match sub i child with
    | none => w
    | some x =>
      let w := { w with fail := setAt w.fail i false,
                        cgas := setAt w.cgas i (match x with | .ok r => r.gasLeft | .error _ => 0),
                        cref := setAt w.cref i (match x with | .ok r => refundOf r | .error _ => 0) }
      match resumeCaller env.ctx.block.rules child p x with
      | .ok s => go (strip s) (afterWordsRun env i (strip s) w)
      | .error _ => w

/-- A frame's gas words read off its run from `e` (`Tree.GasMatch`'s words), children settled by
`sub`. -/
def gasWordsRun (sub : Nat → Frame → Option (Except Fault Frame.Result)) (env : Env) :
    Tree → Frame.State → GasWords → GasWords
  | .charge n k, e, w =>
    if n ≤ e.machine.gasLeft then gasWordsRun sub env k (setGas e (e.machine.gasLeft - n)) w else w
  | .grow n sz rs k, e, w =>
    let c := n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))
    if c ≤ e.machine.gasLeft then gasWordsRun sub env k (setGas e (e.machine.gasLeft - c)) w else w
  | .growR n wd b len sz rs k, e, w =>
    let c := n + wd * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))
    if c ≤ e.machine.gasLeft then gasWordsRun sub env k (setGas e (e.machine.gasLeft - c)) w else w
  | .sload key k, e, w =>
    match effStep env.ctx .sload [key.eval env] e with
    | .ok e' => gasWordsRun sub env k e' w
    | .error _ => w
  | .sstore key val k, e, w =>
    match effStep env.ctx .sstore [key.eval env, val.eval env] e with
    | .ok e' => gasWordsRun sub env k e' w
    | .error _ => w
  | .log ts d k, e, w => gasWordsRun sub env k (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), d.bytes env⟩) w
  | .logR ts h x l k, e, w =>
    gasWordsRun sub env k (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), Mem.range env h x l⟩) w
  | .branch c nz z, e, w => if c.eval env = 0 then gasWordsRun sub env z e w else gasWordsRun sub env nz e w
  | .guard _ _ k, e, w => gasWordsRun sub env k e w
  | .eff op args out k, e, w =>
    let vs := args.map (·.eval env)
    let w := match op, out with
      | .balance, [i] | .extcodehash, [i] | .extcodesize, [i] =>
        { w with cold := setAt w.cold i (decide ((vs.headD 0).toAddress ∉ e.substate.accessedAddresses)) }
      | _, _ => w
    match effRun env.ctx op vs e with
    | .ok (e', _) => gasWordsRun sub env k e' w
    | .error _ => w
  | .extcopy args msize j k, e, w =>
    let vs := args.map (·.eval env)
    let w := { w with cold := setAt w.cold j (decide ((vs.getD 0 0).toAddress ∉ e.substate.accessedAddresses)) }
    match PlainOp.stepCore 0 env.ctx (bareCall e vs (msize.eval env) 0 []) .extcodecopy with
    | .ok s => gasWordsRun sub env k (strip s) w
    | .error _ => w
  | .call op args msize input i _ k, e, w =>
    let vs := args.map (·.eval env)
    callOutRun sub env i (gasWordsRun sub env k)
      (MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0) (input.bytes env)) op)
      (callWordsRun env vs i e w)
  | .callR op args msize h i k, e, w =>
    let vs := args.map (·.eval env)
    callOutRun sub env i (gasWordsRun sub env k)
      (MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0)
        ((List.range (callArg op vs 1)).map fun q => h.byte env (callArg op vs 0 + q))) op)
      (callWordsRun env vs i e w)
  | _, _, w => w


/-- The first node the meter does not cover (`Tree.metered`), named. -/
def unmetered : Tree → Option String
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .guard _ _ k
  | .growR _ _ _ _ _ _ k | .logR _ _ _ _ k => unmetered k
  | .branch _ nz z => (unmetered nz).or (unmetered z)
  | .eff op args out k =>
    if effMetered op args.length out.length then unmetered k else some s!"eff {repr op} {args.length} {out.length}"
  | .extcopy args _ _ k => if args.length == 4 then unmetered k else some "extcopy arity"
  | .call op args _ _ _ _ k | .callR op args _ _ _ k =>
    if callArity op == some args.length then unmetered k else some s!"call {repr op} {args.length}"
  | .selfdestruct _ _ => some "selfdestruct"
  | _ => none

/-- The first access that does not replay on a view, named with its nesting depth. -/
partial def firstFail (d : Nat) : (BlockLog.Key → BlockLog.Val) → List BlockLog.Acc → Option String
  | _, [] => none
  | f, .rd k v :: es =>
    if f k = v then firstFail d f es
    else some s!"depth {d}: read of {match k with | .acct a => s!"account {addrHex a}" | .slot a x => s!"slot {addrHex a} {x.toNat}"}: \
      published {match v with | .word n => s!"{n}" | .acct w => s!"acct nonce {w.nonce} balance {w.balance}"}, view \
      {match f k with | .word n => s!"{n}" | .acct w => s!"acct nonce {w.nonce} balance {w.balance}"}"
  | f, .wr k v :: es => firstFail d (BlockLog.setV f k v) es
  | f, .touch _ _ :: es => firstFail d f es
  | f, .frame evs keep :: es =>
    match firstFail (d + 1) f evs with
    | some w => some w
    | none => match BlockLog.Acc.steps f evs with
      | some g => firstFail d (if keep then g else f) es
      | none => some s!"depth {d}: frame"

/-- The meter of a recorded frame against Jaune's run: `none` when they agree as `FrameGas.Meters`
and `meter_runWith` say (with `Tree.metered` and the path's kind), else what differs. -/
def gasCheck (fr : FrameRec) (k : KeyRes) : Option String := Id.run do
  let some p := k.plan | return some "no plan"
  let some c0 := fr.runs[0]? | return some "no run"
  let env0 := frameEnv p.spec c0 k.env.obs k.env.rd
  let gw := gasWordsRun (fun _ => realSub) env0 p.path (strip c0.state) {}
  let env := { env0 with gas := gw }
  let rules := env.ctx.block.rules
  let m := p.path.meter rules (origOf env.ctx c0.state) env (gaugeOf env.ctx c0.state)
  let kind := p.path.kind env
  if !p.path.metered then return some s!"not metered: {(unmetered p.path).getD "?"}"
  match m, realFrom fr c0 with
  | none, .halted _ => return none
  | some g, .finished _ s =>
    if g.gas == s.machine.gasLeft && g.refund == s.substate.refund && kind == some true then return none
    return some s!"finished: meter gas {g.gas} refund {g.refund} kind {kind}; Jaune gas {s.machine.gasLeft} refund {s.substate.refund}"
  | some g, .reverted _ s =>
    if g.gas == s.machine.gasLeft && kind == some false then return none
    return some s!"reverted: meter gas {g.gas} kind {kind}; Jaune gas {s.machine.gasLeft}"
  | none, r => return some s!"meter halts; Jaune {resKey r}"
  | some g, r => return some s!"meter gas {g.gas}; Jaune {resKey r}"


/-! ## A transaction's accesses, replayed on the recorded state

`linkedAcc` is `CallTreeAcc.KeyTree.acc` for the recorded frames, computed: each frame's path
tree's accesses along its run (`Tree.acc`), the words the table gives its observations and value
transfers read off the run (`wordsRun`), each child's accesses those of its linked child frame.
`accCheck` replays the root's on the view of its entry world (`Acc.steps`) and computes the
transaction's net reads and writes (`Acc.net`): what `TxTreeStmt.keyTree_rootRuns` asks of the
published accesses `evs`, evaluated on a recorded transaction. -/

/-- A call's outcome on the table's words: the caller's account word before the value moves and the
callee's as the transfer reads it (after the caller's debit when they are one account: `CALLCODE`,
or a call to itself; `CallTreeAcc.xferAcc`), then the rest of the frame from the state it resumes
with. -/
def wordsCall (sub : Nat → Frame → Option (Except Fault Frame.Result)) (env : Env) (i : Nat)
    (e : Frame.State) (vs : List U256) (go : Frame.State → BlockLog.Words → BlockLog.Words)
    (o : MessageOp.Outcome) (w : BlockLog.Words) : BlockLog.Words :=
  let acc := e.world.state.get (vs.getD 1 0).toAddress
  let dl := if env.ctx.block.rules.delegationEnabled then getDelegatedCodeAddress acc.code else none
  let w := { w with
    code := setAt w.code i (BlockLog.acctW acc), ccode := setAt w.ccode i acc.code
    dlg := setAt w.dlg i (match dl with | some d => BlockLog.acctW (e.world.state.get d) | none => BlockLog.emptyW)
    caller := setAt w.caller i (BlockLog.acctW (e.world.state.get env.ctx.recipient)) }
  match o with
  | .done (.error _) => w
  | .done (.ok s) => go (strip s) w
  | .spawn child p =>
    let st := child.checkpoint.world.state
    let ctx := child.message.context
    let Wc := BlockLog.acctW (st.get ctx.caller)
    let We := if ctx.recipient = ctx.caller then { Wc with balance := (Wc.balance.toU256 - ctx.value).toNat }
      else BlockLog.acctW (st.get ctx.recipient)
    let w := { w with caller := setAt w.caller i Wc, callee := setAt w.callee i We }
    match sub i child with
    | none => w
    | some x =>
      match resumeCaller env.ctx.block.rules child p x with
      | .ok s => go (strip s) w
      | .error _ => w

/-- The words the block's table gives a frame's accesses, read off its run from `e`: per
observation, the view's word at the observed key; per call, the caller's account word before the
value moves and the callee's as the transfer reads it (after the caller's debit when they are the
same account). -/
def wordsRun (sub : Nat → Frame → Option (Except Fault Frame.Result)) (env : Env) :
    Tree → Frame.State → BlockLog.Words → BlockLog.Words
  | .charge n k, e, w =>
    if n ≤ e.machine.gasLeft then wordsRun sub env k (setGas e (e.machine.gasLeft - n)) w else w
  | .grow n sz rs k, e, w =>
    let c := n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))
    if c ≤ e.machine.gasLeft then wordsRun sub env k (setGas e (e.machine.gasLeft - c)) w else w
  | .growR n wd b len sz rs k, e, w =>
    let c := n + wd * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))
    if c ≤ e.machine.gasLeft then wordsRun sub env k (setGas e (e.machine.gasLeft - c)) w else w
  | .sload key k, e, w =>
    match effStep env.ctx .sload [key.eval env] e with
    | .ok e' => wordsRun sub env k e' w
    | .error _ => w
  | .sstore key val k, e, w =>
    match effStep env.ctx .sstore [key.eval env, val.eval env] e with
    | .ok e' => wordsRun sub env k e' w
    | .error _ => w
  | .log ts d k, e, w => wordsRun sub env k (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), d.bytes env⟩) w
  | .logR ts h x l k, e, w =>
    wordsRun sub env k (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), Mem.range env h x l⟩) w
  | .branch c nz z, e, w => if c.eval env = 0 then wordsRun sub env z e w else wordsRun sub env nz e w
  | .guard _ _ k, e, w => wordsRun sub env k e w
  | .eff op args out k, e, w =>
    let vs := args.map (·.eval env)
    let w := match obsKey env.ctx op vs, out with
      | some key, [i] =>
        let oc : ByteArray := match key with
          | .acct a => (e.world.state.get a).code
          | .slot _ _ => .empty
        { w with obs := setAt w.obs i (BlockLog.view e.world.state key), ocode := setAt w.ocode i oc }
      | _, _ => w
    match effRun env.ctx op vs e with
    | .ok (e', _) => wordsRun sub env k e' w
    | .error _ => w
  | .extcopy args msize _ k, e, w =>
    match PlainOp.stepCore 0 env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env) 0 []) .extcodecopy with
    | .ok s => wordsRun sub env k (strip s) w
    | .error _ => w
  | .call op args msize input i _ k, e, w =>
    let vs := args.map (·.eval env)
    wordsCall sub env i e vs (wordsRun sub env k)
      (MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0) (input.bytes env)) op) w
  | .callR op args msize h i k, e, w =>
    let vs := args.map (·.eval env)
    wordsCall sub env i e vs (wordsRun sub env k)
      (MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0)
        ((List.range (callArg op vs 1)).map fun q => h.byte env (callArg op vs 0 + q))) op) w
  | _, _, w => w

/-! ## What a frame's links ask, evaluated on the recorded run

`Sym.Tree.Linked` is what a frame's accesses leave to other checks. `falseKinds` names the nodes of a
path at which it is `False` by definition; `linkedWhy` names, along the linked run, every other
clause that does not hold. `viewCheck` compares the view a finished frame's accesses replay to with
the world Jaune's run of the frame leaves, at the keys the accesses name. -/

/-- The nodes of a path tree at which `Tree.Linked` is `False` by definition, by kind: a creation and
`SELFDESTRUCT`. -/
def falseKinds : Tree → List String
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .guard _ _ k
  | .growR _ _ _ _ _ _ k | .logR _ _ _ _ k | .eff _ _ _ k | .extcopy _ _ _ k => falseKinds k
  | .branch _ nz z => falseKinds nz ++ falseKinds z
  | .call op _ _ _ _ _ k => (if (callArity op).isNone then ["creation"] else []) ++ falseKinds k
  | .callR op _ _ _ _ k => (if (callArity op).isNone then ["creation"] else []) ++ falseKinds k
  | .selfdestruct _ _ => ["selfdestruct"]
  | _ => []

/-- `CallTreeAcc.XferOk`, decided. -/
def xferOkB (m : Message) (Wc We : BlockLog.AcctW) : Bool :=
  !(m.transfersValue && m.context.value != 0) ||
    (decide ({ Wc with balance := (Wc.balance.toU256 - m.context.value).toNat } ≠ BlockLog.emptyW) &&
     decide ({ We with balance := (We.balance.toU256 + m.context.value).toNat } ≠ BlockLog.emptyW))

/-- `CallTreeAcc.CallCode`, named where it fails. -/
def codeWhy (env : Env) (wd : BlockLog.Words) (i : Nat) : List String :=
  if callCodeB env wd i then []
  else ["call code words"]

/-- The clauses of `Tree.Linked` that do not hold along the run of a path tree from `e`, children
settled by `sub`, named in order (a node at which it is `False` by definition is named by its kind,
and the run goes on past it). An observing instruction of one key is named where the word it returns
is not its observation (`ObsLink` of the table's word, which `wordsRun` reads off the state, is
then false). -/
def linkedWhy (sub : Nat → Frame → Option (Except Fault Frame.Result)) (wd : BlockLog.Words) (env : Env) :
    Tree → Frame.State → List String
  | .charge n k, e =>
    if n ≤ e.machine.gasLeft then linkedWhy sub wd env k (setGas e (e.machine.gasLeft - n)) else []
  | .grow n sz rs k, e =>
    let c := n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))
    if c ≤ e.machine.gasLeft then linkedWhy sub wd env k (setGas e (e.machine.gasLeft - c)) else []
  | .growR n w b len sz rs k, e =>
    let c := n + w * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))
    if c ≤ e.machine.gasLeft then linkedWhy sub wd env k (setGas e (e.machine.gasLeft - c)) else []
  | .sload key k, e =>
    match effStep env.ctx .sload [key.eval env] e with
    | .ok e' => linkedWhy sub wd env k e'
    | .error _ => []
  | .sstore key val k, e =>
    match effStep env.ctx .sstore [key.eval env, val.eval env] e with
    | .ok e' => linkedWhy sub wd env k e'
    | .error _ => []
  | .log ts d k, e =>
    if env.ctx.isStatic then [] else linkedWhy sub wd env k (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), d.bytes env⟩)
  | .logR ts h x l k, e =>
    if env.ctx.isStatic then [] else linkedWhy sub wd env k (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), Mem.range env h x l⟩)
  | .branch c nz z, e => if c.eval env = 0 then linkedWhy sub wd env z e else linkedWhy sub wd env nz e
  | .guard c d k, e => (if decide (c.eval env ≠ 0) = d then [] else ["guard"]) ++ linkedWhy sub wd env k e
  | .eff op args out k, e =>
    let vs := args.map (·.eval env)
    (if op = .sstore then ["eff sstore"] else []) ++
    match effRun env.ctx op vs e with
    | .error _ => []
    | .ok (e', outs) =>
      (match obsKey env.ctx op vs, out with
       | some _, [i] => if outs = [env.obs i] then [] else [s!"obslink {repr op}"]
       | _, _ => if outs = out.map env.obs then [] else [s!"obs {repr op}"]) ++ linkedWhy sub wd env k e'
  | .extcopy args msize j k, e =>
    let vs := args.map (·.eval env)
    match PlainOp.stepCore 0 env.ctx (bareCall e vs (msize.eval env) 0 []) .extcodecopy with
    | .error _ => []
    | .ok s =>
      (if s.machine.memory.data.sliceD (vs.getD 1 0).toNat (vs.getD 3 0).toNat 0 = env.rd j ∧
          (env.rd j).length = (vs.getD 3 0).toNat then [] else ["extcopy bytes"]) ++ linkedWhy sub wd env k (strip s)
  | .call op args msize input i n k, e =>
    let vs := args.map (·.eval env)
    let after : Frame.State → List String := fun s =>
      (if s.machine.stack = [env.obs i] then [] else ["call status"]) ++
      (if s.machine.returnData = env.rd i ∧ (env.rd i).length < W then [] else ["call return data"]) ++
      (if min (callArg op vs 3) (env.rd i).length = n then [] else ["call output length"]) ++
      linkedWhy sub wd env k (strip s)
    (if (callArity op).isSome then [] else ["creation"]) ++ codeWhy env wd i ++
    match MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0) (input.bytes env)) op with
    | .done (.error _) => []
    | .done (.ok s) => after s
    | .spawn child p =>
      (if xferOkB child.message (wd.caller i) (wd.callee i) then [] else ["transfer empties an account"]) ++
      match sub i child with
      | none => ["no child statement"]
      | some x =>
        (match x with | .ok _ => [] | .error _ => ["child fault"]) ++
        match resumeCaller env.ctx.block.rules child p x with
        | .ok s => after s
        | .error _ => []
  | .callR op args msize h i k, e =>
    let vs := args.map (·.eval env)
    let after : Frame.State → List String := fun s =>
      (if s.machine.stack = [env.obs i] then [] else ["call status"]) ++
      (if s.machine.returnData = env.rd i ∧ (env.rd i).length < W then [] else ["call return data"]) ++
      linkedWhy sub wd env k (strip s)
    (if (callArity op).isSome then [] else ["creation"]) ++ codeWhy env wd i ++
    match MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0)
        ((List.range (callArg op vs 1)).map fun q => h.byte env (callArg op vs 0 + q))) op with
    | .done (.error _) => []
    | .done (.ok s) => after s
    | .spawn child p =>
      (if xferOkB child.message (wd.caller i) (wd.callee i) then [] else ["transfer empties an account"]) ++
      match sub i child with
      | none => ["no child statement"]
      | some x =>
        (match x with | .ok _ => [] | .error _ => ["child fault"]) ++
        match resumeCaller env.ctx.block.rules child p x with
        | .ok s => after s
        | .error _ => []
  | .selfdestruct _ _, _ => ["selfdestruct"]
  | _, _ => []

/-- Every key the accesses name, in order, with repeats. -/
partial def accKeys : List BlockLog.Acc → List BlockLog.Key
  | [] => []
  | .rd k _ :: es | .wr k _ :: es | .touch k _ :: es => k :: accKeys es
  | .frame evs _ :: es => accKeys evs ++ accKeys es

def keyStr : BlockLog.Key → String
  | .acct a => s!"account {addrHex a}"
  | .slot a x => s!"slot {addrHex a} {x.toNat}"

/-- For a frame that finishes (Jaune's run `r` from the entry state `e0`): the view its accesses
replay to on `e0`'s view, and the warm view on `e0`'s accessed sets, against the world and the
accessed sets Jaune's run leaves, at every key the accesses name. `none` when they agree, or when the
frame does not finish or the accesses do not replay (`accCheck` names those). -/
def viewCheck (e0 : Frame.State) (evs : List BlockLog.Acc) (r : Res) : Option String :=
  match r with
  | .finished _ s =>
    match BlockLog.Acc.steps (BlockLog.view e0.world.state) evs, BlockLog.Acc.wsteps (warmOf e0.substate) evs with
    | some g, some w =>
      let ks := accKeys evs
      match ks.find? (fun k => decide (g k ≠ BlockLog.view s.world.state k)) with
      | some k => some s!"the replay's view differs from Jaune's final world at {keyStr k}"
      | none =>
        match ks.find? (fun k => decide (w k ≠ warmOf s.substate k)) with
        | some k => some s!"the replay's warmth differs from Jaune's final accessed sets at {keyStr k}"
        | none => none
    | _, _ => none
  | _ => none

/-- A frame's statement at a running frame (`keyStmt`), decided: its plan and environment when the
frame runs the keyed code from its first instruction with empty stack and memory and its words meet
`KeyHyp`. -/
def appliesAt (k : KeyRes) (cr : Frame.Running) : Option (PathPlan × Env) := do
  let p ← k.plan
  let env := frameEnv p.spec cr k.env.obs k.env.rd
  if cr.pc == 0 && cr.state.machine.stack.isEmpty && cr.state.machine.memory.size == 0 &&
      cr.context.code == k.bytes && keyHypB p.spec k.pubV env then some (p, env) else none

/-- The child frame of `fr` its call `i` opens (`CallTree.resAt`: the child statement published for
the call, the recorded frame whose opening instruction is `i`; `KeyFrame.call`). -/
def pickKid (frames : Array FrameRec) (fr : FrameRec) (i : Nat) : Option FrameRec :=
  frames.find? fun kf => kf.parent == some (fr.frame, i)

/-- A frame's statement evaluated at a running frame: its linked result (`CallTree.res`) and its
accesses (`KeyTree.acc`). -/
structure Linked where
  res : Res
  acc : List BlockLog.Acc
  /-- The frame's own clauses of `Tree.Linked` that do not hold along the run (`linkedWhy`). -/
  why : List String

/-- One child a frame's linked run opens: its call's index, the child, its settled result and its
accesses. -/
structure KidRun where
  idx : Nat
  child : Frame
  x : Option (Except Fault Frame.Result)
  acc : List BlockLog.Acc

mutual
/-- **A frame's statement evaluated once.** Every child the linked run of the frame's tree opens is
evaluated once (`kidsRun`, in the run's order, each at the running frame the caller's tree computes);
the result, the table's words (`wordsRun`), the gas words (`gasWordsRun`, children's results the
linked ones) and the accesses (`Sym.Tree.acc`) then read the children from that list. -/
partial def evalFrame (frames : Array FrameRec) (keys : Std.HashMap Nat KeyRes) (fr : FrameRec)
    (cr : Frame.Running) : Option Linked := do
  let k ← keys[fr.frame]?
  let (p, env) ← appliesAt k cr
  let e0 := strip cr.state
  let kids := kidsRun frames keys fr env p.path e0 []
  let find := fun (i : Nat) => kids.find? fun kr => kr.idx == i
  let sub : Nat → Frame → Option (Except Fault Frame.Result) := fun i child =>
    match enter child with
    | .done r => some r
    | .run _ => (find i).bind (·.x)
  let subAcc : Nat → Frame → List BlockLog.Acc := fun i child =>
    match enter child with
    | .done _ => []
    | .run _ => ((find i).map (·.acc)).getD []
  let wd := wordsRun sub env p.path e0 {}
  let envG := { env with gas := gasWordsRun sub env p.path e0 {} }
  return ⟨p.path.runWith sub env e0,
    p.path.acc subAcc sub wd envG (origOf env.ctx cr.state) (gaugeOf env.ctx e0) e0,
    linkedWhy sub wd envG p.path e0⟩

/-- The children the linked run of a frame's tree opens, each evaluated once, newest first. -/
partial def kidsRun (frames : Array FrameRec) (keys : Std.HashMap Nat KeyRes) (fr : FrameRec) (env : Env) :
    Tree → Frame.State → List KidRun → List KidRun
  | .charge n k, e, a =>
    if n ≤ e.machine.gasLeft then kidsRun frames keys fr env k (setGas e (e.machine.gasLeft - n)) a else a
  | .grow n sz rs k, e, a =>
    let c := n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))
    if c ≤ e.machine.gasLeft then kidsRun frames keys fr env k (setGas e (e.machine.gasLeft - c)) a else a
  | .growR n wd b len sz rs k, e, a =>
    let c := n + wd * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))
    if c ≤ e.machine.gasLeft then kidsRun frames keys fr env k (setGas e (e.machine.gasLeft - c)) a else a
  | .sload key k, e, a =>
    match effStep env.ctx .sload [key.eval env] e with
    | .ok e' => kidsRun frames keys fr env k e' a
    | .error _ => a
  | .sstore key val k, e, a =>
    match effStep env.ctx .sstore [key.eval env, val.eval env] e with
    | .ok e' => kidsRun frames keys fr env k e' a
    | .error _ => a
  | .log ts d k, e, a => kidsRun frames keys fr env k (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), d.bytes env⟩) a
  | .logR ts h x l k, e, a =>
    kidsRun frames keys fr env k (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), Mem.range env h x l⟩) a
  | .branch c nz z, e, a => if c.eval env = 0 then kidsRun frames keys fr env z e a else kidsRun frames keys fr env nz e a
  | .guard _ _ k, e, a => kidsRun frames keys fr env k e a
  | .eff op args _ k, e, a =>
    match effRun env.ctx op (args.map (·.eval env)) e with
    | .ok (e', _) => kidsRun frames keys fr env k e' a
    | .error _ => a
  | .extcopy args msize _ k, e, a =>
    match PlainOp.stepCore 0 env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env) 0 []) .extcodecopy with
    | .ok s => kidsRun frames keys fr env k (strip s) a
    | .error _ => a
  | .call op args msize input i _ k, e, a =>
    let vs := args.map (·.eval env)
    kidOut frames keys fr env k i a (MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0) (input.bytes env)) op)
  | .callR op args msize h i k, e, a =>
    let vs := args.map (·.eval env)
    kidOut frames keys fr env k i a (MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0)
      ((List.range (callArg op vs 1)).map fun q => h.byte env (callArg op vs 0 + q))) op)
  | _, _, a => a

/-- A call node's outcome: a child opened is evaluated once and recorded, and the run goes on from
the state its caller resumes with. -/
partial def kidOut (frames : Array FrameRec) (keys : Std.HashMap Nat KeyRes) (fr : FrameRec) (env : Env)
    (k : Tree) (i : Nat) (a : List KidRun) : MessageOp.Outcome → List KidRun
  | .done (.error _) => a
  | .done (.ok s) => kidsRun frames keys fr env k (strip s) a
  | .spawn child p =>
    let (x, ca) : Option (Except Fault Frame.Result) × List BlockLog.Acc := match enter child with
      | .done r => (some r, [])
      | .run cr' => match (pickKid frames fr i).bind fun kf => evalFrame frames keys kf cr' with
        | some l => (Res.settled child l.res, l.acc)
        | none => (none, [])
    let a := ⟨i, child, x, ca⟩ :: a
    match x with
    | none => a
    | some x =>
      match resumeCaller env.ctx.block.rules child p x with
      | .ok s => kidsRun frames keys fr env k (strip s) a
      | .error _ => a
end

/-- `CallTree.res` of the recorded frames, computed (`evalFrame`). -/
def linkedRes (frames : Array FrameRec) (keys : Std.HashMap Nat KeyRes) (fr : FrameRec) (cr : Frame.Running) :
    Option Res :=
  (evalFrame frames keys fr cr).map (·.res)

/-- `KeyTree.acc` of the recorded frames, computed, with the table's words read off the run (`evalFrame`). -/
def linkedAcc (frames : Array FrameRec) (keys : Std.HashMap Nat KeyRes) (fr : FrameRec) (cr : Frame.Running) :
    Option (List BlockLog.Acc) :=
  (evalFrame frames keys fr cr).map (·.acc)

/-- The first touch whose warmth the warm replay does not see, named with its nesting depth. -/
partial def firstWarmFail (d : Nat) : (BlockLog.Key → Bool) → List BlockLog.Acc → Option String
  | _, [] => none
  | w, .touch k was :: es =>
    if w k = was then firstWarmFail d (fun x => decide (x = k) || w x) es
    else some s!"depth {d}: touch of {match k with | .acct a => s!"account {addrHex a}" | .slot a x => s!"slot {addrHex a} {x.toNat}"}: published {if was then "warm" else "cold"}"
  | w, .frame evs keep :: es =>
    match firstWarmFail (d + 1) w evs with
    | some m => some m
    | none => match BlockLog.Acc.wsteps w evs with
      | some w' => firstWarmFail d (if keep then w' else w) es
      | none => some s!"depth {d}: frame"
  | w, _ :: es => firstWarmFail d w es

/-- The number of accesses, frames counted with their contents. -/
partial def accCount : List BlockLog.Acc → Nat
  | [] => 0
  | .frame evs _ :: es => 1 + accCount evs + accCount es
  | _ :: es => 1 + accCount es

/-- The root's accesses replayed on the view of its entry world, and the transaction's net reads
and writes: `none` when both succeed, else what fails. -/
def accCheck (cr : Frame.Running) (evs? : Option (List BlockLog.Acc)) : Nat × Option String :=
  match evs? with
  | none => (0, some "no accesses (a statement does not apply)")
  | some evs =>
    let n := accCount evs
    match BlockLog.Acc.steps (BlockLog.view cr.state.world.state) evs, BlockLog.Acc.net evs with
    | some _, some _ =>
      match BlockLog.Acc.wsteps (warmOf cr.state.substate) evs with
      | some _ => (n, none)
      | none => (n, some s!"the accesses' warmth does not replay on the entry's accessed sets: {(firstWarmFail 0 (warmOf cr.state.substate) evs).getD "?"}")
    | none, _ => (n, some s!"the accesses do not replay on the entry view: {(firstFail 0 (BlockLog.view cr.state.world.state) evs).getD "?"}")
    | some _, none => (n, some "the accesses replay but are not consistent in themselves")

end Dreggference.Evm.TxKeys
