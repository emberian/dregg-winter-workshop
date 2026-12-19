-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Census
import Dreggference.Evm.LowerCost
import Dreggference.Evm.SlabSolve
import Dreggference.Evm.CallTree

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
def keyHypB (P : PathSpec) (pubV : List (BitVec 64)) (env : Env) : Bool :=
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
    | some (h, _, _) => (memWord env h (pubNat pubV (P.nmb + j))).toNat == pubNat pubV (P.nmb + P.nm + j)
    | none => true) &&
  ((List.range P.nr).all fun j =>
    match P.plan.reqs[j]? with
    | some (h, _, _) =>
      (Bytes.keccak (memBytes env h (pubNat pubV (P.nrb + j)) (pubNat pubV (P.nrb + P.nr + j)))).toNat ==
        pubNat pubV (P.nrb + 2 * P.nr + j)
    | none => true)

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

/-- The frame's shape, plan, key circuit and, if `solve`, its witness. -/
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
      let r := (lowerPathH P).run SlabSt.empty
      let cc := r.2.toCircuit
      let pubV := (pubWords P env).flatMap limbs64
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
      if !solve then return kr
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

/-- `CallTree.res` of the recorded frames, computed: the frame's path tree at `cr`, if its
statement applies there (`keyStmt`), read with each child's settled result from the child frame's
own linked result. -/
partial def linkedRes (frames : Array FrameRec) (keys : Std.HashMap Nat KeyRes) (feats : List Feature)
    (fr : FrameRec) (cr : Frame.Running) : Option Res := do
  let k ← keys[fr.frame]?
  let p ← k.plan
  let env := frameEnv p.spec cr k.env.obs k.env.rd
  let applies := cr.pc == 0 && cr.state.machine.stack.isEmpty && cr.state.machine.memory.size == 0 &&
    cr.context.code == k.bytes && keyHypB p.spec k.pubV env
  if !applies then none
  let kids := kidsOf frames fr
  let sub : Frame → Option (Except Fault Frame.Result) := fun child =>
    match enter child with
    | .done r => some r
    | .run cr' =>
      -- the first child frame whose statement applies (`CallTree.first`)
      (kids.toList.filter fun k => k.message.gas == child.message.gas &&
          k.ctx.calldata == child.message.context.calldata &&
          k.ctx.recipient == child.message.context.recipient).firstM (m := Option)
        (fun kf => linkedRes frames keys feats kf cr') |>.bind (Res.settled child)
  return p.path.runWith sub env (strip cr.state)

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

end Dreggference.Evm.TxKeys
