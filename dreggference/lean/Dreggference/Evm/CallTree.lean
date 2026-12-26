-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PathKey
import Dreggference.Evm.SegFrame
import Dreggference.Evm.SymCallLink
import Dreggference.Evm.TxAccess
import Dreggference.Evm.SymLoads
import Dreggference.Evm.SymMeter

/-!
# A transaction's call tree: frame statements linked through their call records

A transaction that runs code runs a tree of frames. Each frame that runs code has a statement: for
the running frames it applies to, a branch-free tree and the environment it is read in
(`CallTree.node`). `CallTree.res` reads a frame's tree with each child's settled result taken from
its children's statements (`Tree.runWith`): a child that settles at entry (a precompile, an
account without code, a call that fails at entry) settles as Jaune's `enter` says, a function of
its message and the world it is entered on (for a precompile, `Precompile.run` on its input,
`precompile_record`); a child that runs code settles as the child statement published for its call (`CallTree.idx`, the
call's index in the parent's tree) says where it applies to the child's running frame; a child with no
such statement, or whose statement does not apply, makes the result `off`. No child's
`Frame.run` occurs in `CallTree.res`.

`CallTree.res_sound`: if every node's statement is its frame's (`CallTree.Sound`), every frame a
call tree's root applies to runs as the call tree's result wherever that result is not `off`. The
proof is `compose` at every level: a child's composed result agrees with the child's run
(induction), so it settles the child as Jaune does (`settled_of_callee`), and the parent's tree
with those settled results is the parent's tree with Jaune's (`Tree.runWith_offOr`).

`keyStmt` is the statement of a path template (`PathKey`): it applies to a running frame at its
first instruction that runs the keyed code and whose words are the published words (`KeyHyp`, in
the environment the frame's context, entry storage, the observations and return data give), and
gives the template's path tree. `keyStmt_sound`: a key some witness satisfies gives a sound
statement. A frame may instead be supplied as a chain of regions of its code (`Seg.Extent`: a basic block,
or a longer one past `JUMPI`s), each an instance of its template keyed by the code, the region's start pc
and its extent (`FrameKey.segs`, `Seg.segStmt`,
`Seg.segStmt_sound`: the instances linked through their route maps compose to the frame's run;
their published words are held to `KeyRest` and their memory accesses to the frame's part of the
block's read/write table, `KeyFrame.mtab`, `Seg.MemTable.Holds`).
A call tree of accepted frames, of either form, is therefore sound (`keyTree_sound`), and the root
frame of the transaction runs as the linked result of its frames' trees.

What links a parent to a child is the child's running frame: the parent's tree computes the
child's message and entry state (Jaune's `MessageOp.step` on the parent's state), and the child's
statement applies when the child's published words are that frame's words: its call data, caller,
value and context words (the atoms), and the words of its recipient's storage it reads at entry.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit
set_option autoImplicit false

/-! ## Call trees -/

/-- A tree of frame statements: the index of the call in the parent's tree that opens the frame
(the observation of the call's status word; unused at the root), a statement about the running
frames it applies to, and the statements of the frame's children. -/
inductive CallTree where
  | node (idx : Nat) (stmt : Frame.Running → Option (Tree × Env)) (kids : List CallTree)

/-- The index of the call that opens a call tree's frame. -/
def CallTree.idx : CallTree → Nat
  | .node i _ _ => i

mutual
/-- The result a call tree's statement gives a running frame: its tree read with the children's
results in place of the children's runs, the child of call `i` read by the statement the frame's
children publish for call `i`. -/
def CallTree.res : CallTree → Frame.Running → Option Res
  | .node _ stmt kids, cr =>
    match stmt cr with
    | some (t, env) =>
      some (t.runWith (fun i child => match enter child with
        | .done r => some r
        | .run cr' => (CallTree.resAt kids i cr').bind (Res.settled child)) env (strip cr.state))
    | none => none
/-- The result of the first statement of the list published for call `i`. -/
def CallTree.resAt : List CallTree → Nat → Frame.Running → Option Res
  | [], _, _ => none
  | k :: ks, i, cr => if k.idx = i then k.res cr else CallTree.resAt ks i cr
end

/-- The settled results a frame's children's statements give its children, by call. -/
def CallTree.sub (kids : List CallTree) (i : Nat) (child : Frame) : Option (Except Fault Frame.Result) :=
  match enter child with
  | .done r => some r
  | .run cr => (CallTree.resAt kids i cr).bind (Res.settled child)

theorem CallTree.res_node (i : Nat) (stmt : Frame.Running → Option (Tree × Env)) (kids : List CallTree)
    (cr : Frame.Running) :
    (CallTree.node i stmt kids).res cr =
      (stmt cr).map fun (t, env) => t.runWith (CallTree.sub kids) env (strip cr.state) := by
  simp only [CallTree.res]
  cases stmt cr with
  | none => rfl
  | some p => obtain ⟨t, env⟩ := p; rfl

mutual
/-- Every statement of the call tree is its frame's: on every running frame it applies to, the
frame's run agrees with the statement's tree. -/
def CallTree.Sound : CallTree → Prop
  | .node _ stmt kids =>
    (∀ cr t env, stmt cr = some (t, env) → (Res.of (Frame.run cr)).Agrees (t.run env (strip cr.state))) ∧
      CallTree.AllSound kids
def CallTree.AllSound : List CallTree → Prop
  | [] => True
  | k :: ks => k.Sound ∧ CallTree.AllSound ks
end

/-- A node whose statements are sound has children whose statements are sound. -/
theorem CallTree.Sound.kids {j : Nat} {stmt : Frame.Running → Option (Tree × Env)} {kids : List CallTree}
    (h : (CallTree.node j stmt kids).Sound) : CallTree.AllSound kids := by
  obtain ⟨_, hk⟩ := h
  exact hk

mutual
/-- **A call tree's result is its root frame's run.** -/
theorem CallTree.res_sound : ∀ (T : CallTree), T.Sound → ∀ (cr : Frame.Running) (r : Res),
    T.res cr = some r → (Res.of (Frame.run cr)).Agrees r
  | .node j stmt kids, hT, cr, r, h => by
    obtain ⟨hs, -⟩ := id hT
    rw [CallTree.res_node] at h
    cases hst : stmt cr with
    | none => rw [hst] at h; cases h
    | some p =>
      obtain ⟨t, env⟩ := p
      rw [hst] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hsub : SubSound (CallTree.sub kids) := by
        intro i child x hx
        unfold CallTree.sub at hx
        split at hx
        · rename_i r0 hen
          cases hx
          unfold settled
          rw [hen]
        · rename_i cr' hen
          cases hf : CallTree.resAt kids i cr' with
          | none => rw [hf] at hx; cases hx
          | some r' =>
            rw [hf] at hx
            exact settled_of_callee hen (CallTree.resAt_sound kids (CallTree.Sound.kids hT) i cr' r' hf) hx
      exact (hs cr t env hst).of_offOr (Tree.runWith_offOr hsub env t (strip cr.state))
theorem CallTree.resAt_sound : ∀ (ks : List CallTree), CallTree.AllSound ks →
    ∀ (i : Nat) (cr : Frame.Running) (r : Res), CallTree.resAt ks i cr = some r → (Res.of (Frame.run cr)).Agrees r
  | [], _, _, _, _, h => by cases h
  | k :: ks, hks, i, cr, r, h => by
    obtain ⟨hk, hrest⟩ := hks
    simp only [CallTree.resAt] at h
    split at h
    · exact CallTree.res_sound k hk cr r h
    · exact CallTree.resAt_sound ks hrest i cr r h
end

/-! ## Path templates as frame statements -/

theorem Env.withDefs_ctx (env : Env) (defs : List (Nat × Expr)) :
    (env.withDefs defs).ctx = env.ctx ∧ (env.withDefs defs).store = env.store ∧
      (env.withDefs defs).rd = env.rd := by
  rw [Env.withDefs_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- **The entry storage a path's published records give**: at record `j`'s key (word `nb + j`),
record `j`'s read (word `nb + nl + j`), the first record of that key; zero at every other key. -/
def recStore (P : PathSpec) (pubIo : List (BitVec 64)) : U256 → U256 := fun k =>
  match (List.range P.nl).find? (fun j => decide ((pubNat pubIo (P.nb + j)).toU256 = k)) with
  | some j => (pubNat pubIo (P.nb + P.nl + j)).toU256
  | none => 0

/-- The keys of the entry storage a path statement reads, in its environment: every key its tree,
its definitions and its atoms load (`SymLoads`), and every record key. -/
def keyLoads (P : PathSpec) (path : Tree) (pubIo : List (BitVec 64)) (env : Env) : List U256 :=
  path.loads env ++ Expr.loadsAll env (P.defs.map Prod.snd) ++ Expr.loadsAll env P.plan.base ++
    (List.range P.nl).map (fun j => (pubNat pubIo (P.nb + j)).toU256) ++
    (P.plan.mems.flatMap fun x => x.1.loads env) ++ P.plan.reqs.flatMap fun x => x.1.loads env

open Classical in
/-- **The statement of a path template**: for a running frame at its first instruction, with
empty stack and memory, that runs `code` at a fork with the extensions `feats`, the template's
path tree in the environment of its context, the observations `obs`, the return data `rd` and the
entry storage its published records give (`recStore`; the plan's definitions set, `Env.withDefs`),
where the published words are `pubIo` in that environment (`KeyHyp`) and the frame's state holds
the published entry storage at every key the statement loads (`keyLoads`). The environment is a
function of the published words and the frame's context; the state enters only through the
recipient's storage at the keys `keyLoads` lists. -/
noncomputable def keyStmt (feats : List Feature) (code : ByteArray) (sh : Shape)
    (pubIo : List (BitVec 64)) (obs : Nat → U256) (rd : Nat → Bytes) :
    Frame.Running → Option (Tree × Env) := fun cr =>
  match pathPlan feats code sh with
  | none => none
  | some p =>
    let env : Env :=
      Env.withDefs { ctx := cr.context, store := recStore p.spec pubIo, obs, rd } p.spec.defs
    if cr.pc = 0 ∧ cr.state.machine.stack = [] ∧ cr.state.machine.memory = .empty ∧
        cr.context.code = code ∧ (∀ f ∈ feats, f.get cr.context.block.rules.opcodes = true) ∧
        KeyHyp p.spec pubIo env ∧
        StoreAt env (storeOf cr.context cr.state) (keyLoads p.spec p.path pubIo env) then
      some (p.path, env)
    else none

/-- The published words hold in the environment of the frame's own entry storage when that
storage agrees with the published one at every key the statement loads. -/
theorem KeyHyp.of_store {P : PathSpec} {path : Tree} {pubIo : List (BitVec 64)} {env : Env}
    {σ : U256 → U256} (hyp : KeyHyp P pubIo env) (hσ : StoreAt env σ (keyLoads P path pubIo env)) :
    KeyHyp P pubIo { env with store := σ } := by
  have hdefs : StoreAt env σ (Expr.loadsAll env (P.defs.map Prod.snd)) := hσ.left.left.left.left.right
  have hbase : StoreAt env σ (Expr.loadsAll env P.plan.base) := hσ.left.left.left.right
  have hrec : StoreAt env σ ((List.range P.nl).map fun j => (pubNat pubIo (P.nb + j)).toU256) := hσ.left.left.right
  have hmem : StoreAt env σ (P.plan.mems.flatMap fun x => x.1.loads env) := hσ.left.right
  have hreq : StoreAt env σ (P.plan.reqs.flatMap fun x => x.1.loads env) := hσ.right
  refine ⟨fun i e hm => ?_, fun j e hj => ?_, fun j hj => ?_, hyp.cds, fun j h be d hj ha => ?_,
    fun j h x l hj => ?_⟩
  · rw [Expr.eval_store env σ e (fun k hk => hdefs k (List.mem_flatMap.mpr
      ⟨e, List.mem_map.mpr ⟨(i, e), hm, rfl⟩, hk⟩))]
    exact hyp.defs i e hm
  · rw [Expr.eval_store env σ e (fun k hk => hbase k (List.mem_flatMap.mpr
      ⟨e, List.mem_of_getElem? hj, hk⟩))]
    exact hyp.atoms j e hj
  · show (σ _).toNat = _
    rw [hrec _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
    exact hyp.reads j hj
  · have hb := Mem.byte_store env σ h (fun k hk => hmem k (List.mem_flatMap.mpr
      ⟨(h, be, d), List.mem_of_getElem? hj, hk⟩))
    have e : memWord { env with store := σ } h (pubNat pubIo (P.nmb + j)) =
        memWord env h (pubNat pubIo (P.nmb + j)) := by
      unfold memWord memBytes; rw [hb]
    rw [e]
    exact hyp.mems j h be d hj ha
  · have hb := Mem.byte_store env σ h (fun k hk => hreq k (List.mem_flatMap.mpr
      ⟨(h, x, l), List.mem_of_getElem? hj, hk⟩))
    have e : ∀ p n, memBytes { env with store := σ } h p n = memBytes env h p n := by
      intro p n; unfold memBytes; rw [hb]
    rw [e]
    exact hyp.reqs j h x l hj

/-- **An accepted key is a sound frame statement.** Who discharges `hacc`: the proof of the
frame's path circuit, verified against `pathKey feats code sh`, which the receiver computes from
the code it knows by hash and the published shape. -/
theorem keyStmt_sound {feats : List Feature} {code : ByteArray} {sh : Shape} {pubIo : List (BitVec 64)}
    (hacc : ∃ w, (pathKey feats code sh).Sat pubIo w) (obs : Nat → U256) (rd : Nat → Bytes) :
    ∀ cr t env, keyStmt feats code sh pubIo obs rd cr = some (t, env) →
      (Res.of (Frame.run cr)).Agrees (t.run env (strip cr.state)) := by
  obtain ⟨w, hsat⟩ := hacc
  obtain ⟨p, hp, hstmt⟩ := pathKey_sound hsat
  intro cr t env h
  unfold keyStmt at h
  rw [hp] at h
  dsimp only at h
  split at h
  · rename_i hc
    obtain ⟨hpc, hs, hm, hcode, hf, hyp, hσ⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hctx, _, _⟩ := Env.withDefs_ctx
      { ctx := cr.context, store := recStore p.spec pubIo, obs, rd } p.spec.defs
    let envP := Env.withDefs { ctx := cr.context, store := recStore p.spec pubIo, obs, rd } p.spec.defs
    let envR : Env := { envP with store := storeOf cr.context cr.state }
    have hctxR : envR.ctx = cr.context := hctx
    have h1 := (hstmt envR (by rw [hctxR]; exact hcode) (by rw [hctxR]; exact hf)
      (KeyHyp.of_store hyp hσ)).2 cr.state hs hm (by show storeOf _ _ = _; rw [hctxR])
    rw [Tree.run_store envP _ p.path _ hσ.left.left.left.left.left] at h1
    have hrun : Frame.run cr = Frame.run ⟨0, envR.ctx, cr.state⟩ := by
      rw [hctxR]
      obtain ⟨pc, c, st⟩ := cr
      simp only at hpc
      subst hpc
      rfl
    rw [hrun]
    exact h1
  · cases h

/-- How a frame's circuit is supplied: one whole-path circuit (`pathKey` of the frame's shape, with
its public words), the specification and the form for hot paths; or the regions of the code its run goes
along, each an instance of its template (`segKey` of the code, the region's start pc and extent, with the
instance's public words: `Seg.Stage`). -/
inductive FrameKey where
  | path (shape : Shape) (pubIo : List (BitVec 64))
  | segs (stages : List Seg.Stage)

/-- How a frame ends, in the words its caller and the transaction's settlement read: finished
with its gas left and refund counter, reverted with its gas left, or halted. -/
inductive FrameEnd where
  | finished (gasLeft : Nat) (refund : Int)
  | reverted (gasLeft : Nat)
  | halted

/-- A frame's published gas words: its gas words (`Sym.GasWords`, read by its meter), the gauge it
enters with (its gas given; the recipient's warm keys and storage, compared with the state only at
the keys its storage instructions read before its first call; refund counter zero, as Jaune's
`Frame.startState` sets it), the original storage its `SSTORE`s price against, and its ending
(bridge6-gas-rows.txt lists the words in the order the lowering publishes them). -/
structure FrameGas where
  gas : GasWords := {}
  gauge0 : Gauge := ⟨0, fun _ => false, fun _ => 0, 0⟩
  orig : U256 → U256 := fun _ => 0
  fend : FrameEnd := .halted

/-- **A frame's gas words are its meter's**: on its tree and environment the meter covers every
node, and from the entry gauge it ends as the published ending says: `none` for a halt; for a finish
a path that reaches a return or stop (`Tree.kind`) with the gas left and refund counter; for a revert
a path that reaches a revert with the gas left. Who discharges it: the frame circuit's gas rows (the
lowering), which check each node's price against one running gas word, and its ending's kind. -/
def FrameGas.Meters (fg : FrameGas) (t : Tree) (env : Env) : Prop :=
  t.metered = true ∧
  match fg.fend with
  | .finished gl rf => t.kind env = some true ∧
      ∃ G, t.meter env.ctx.block.rules fg.orig env fg.gauge0 = some G ∧ G.gas = gl ∧ G.refund = rf
  | .reverted gl => t.kind env = some false ∧
      ∃ G, t.meter env.ctx.block.rules fg.orig env fg.gauge0 = some G ∧ G.gas = gl
  | .halted => t.meter env.ctx.block.rules fg.orig env fg.gauge0 = none

/-- A result that ends as a published ending says. -/
def FrameEnd.Res : FrameEnd → Res → Prop
  | .finished gl rf, r => ∃ out s, r = .finished out s ∧ s.machine.gasLeft = gl ∧ s.substate.refund = rf
  | .reverted gl, r => ∃ out s, r = .reverted out s ∧ s.machine.gasLeft = gl
  | .halted, r => ∃ v, r = .halted v

/-- What a published ending hands its caller: the gas left, and what it adds to the caller's refund
counter (a finish's counter; nothing after a revert or a halt, which hands back no gas). -/
def FrameEnd.words : FrameEnd → Nat × Int
  | .finished gl rf => (gl, rf)
  | .reverted gl => (gl, 0)
  | .halted => (0, 0)

/-- **A metered frame's run ends as its published ending says.** Without state gas: where the
frame's gas words are its meter's (`Meters`) and the meter is the gas of the run from the entry gauge
(`SymMeter.Tree.meter_runWith`), a run that is not `off` finishes, reverts or halts as `fend`
says, with its gas left and refund. -/
theorem FrameGas.res {fg : FrameGas} {t : Tree} {env : Env} {sub : Nat → Frame → Option (Except Fault Frame.Result)}
    {e : Frame.State} (hsg : env.ctx.block.rules.stateGas = none) (hM : fg.Meters t env)
    (hmo : MeterOk (t.meter env.ctx.block.rules fg.orig env fg.gauge0) (t.runWith sub env e))
    (hoff : t.runWith sub env e ≠ .off) : fg.fend.Res (t.runWith sub env e) := by
  obtain ⟨hmt, hf⟩ := hM
  have hk := Tree.kind_runWith sub env hsg t e hmt
  generalize t.runWith sub env e = r at hmo hoff hk
  cases hfe : fg.fend with
  | finished gl rf =>
    rw [hfe] at hf
    obtain ⟨hkind, G, hG, hgl, hrf⟩ := hf
    rw [hG] at hmo
    rcases hmo with h | ⟨out, s, hr | hr, hg, hrr⟩
    · exact absurd h hoff
    · exact ⟨out, s, hr, hg.trans hgl, hrr.trans hrf⟩
    · subst hr; rw [hkind] at hk; simp [Res.kind] at hk
  | reverted gl =>
    rw [hfe] at hf
    obtain ⟨hkind, G, hG, hgl⟩ := hf
    rw [hG] at hmo
    rcases hmo with h | ⟨out, s, hr | hr, hg, _⟩
    · exact absurd h hoff
    · subst hr; rw [hkind] at hk; simp [Res.kind] at hk
    · exact ⟨out, s, hr, hg.trans hgl⟩
  | halted =>
    rw [hfe] at hf
    rw [hf] at hmo
    rcases hmo with h | h
    · exact absurd h hoff
    · exact h

/-- **A call child that ends as published hands its caller the published words.** Without state
gas, a call child whose result ends as `fe` says settles to a result (not a fault) whose gas left
and refund are `fe.words`. -/
theorem FrameEnd.settled {fe : FrameEnd} {r : Sym.Res} {child : Frame} {x : Except Fault Frame.Result}
    (hk : child.message.kind = .call) (hsg : child.message.context.block.rules.stateGas = none)
    (hr : fe.Res r) (hx : Res.settled child r = some x) :
    ∃ res, x = .ok res ∧ res.gasLeft = fe.words.1 ∧ refundOf res = fe.words.2 := by
  cases fe with
  | finished gl rf =>
    obtain ⟨out, s, rfl, hg, hrf⟩ := hr
    simp only [Res.settled, Jaune.settle, hk, Option.some.injEq] at hx
    subst hx
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [Frame.Result.ofSuccess, Frame.Result.gasLeft, FrameEnd.words]
      rw [← hg]; unfold Frame.State.recordTouch; split <;> rfl
    · simp only [Frame.Result.ofSuccess, refundOf, FrameEnd.words]
      rw [← hrf]; unfold Frame.State.recordTouch; split <;> rfl
  | reverted gl =>
    obtain ⟨out, s, rfl, hg⟩ := hr
    simp only [Res.settled, Jaune.settle, hsg, Option.some.injEq] at hx
    subst hx
    exact ⟨_, rfl, hg, rfl⟩
  | halted =>
    obtain ⟨v, rfl⟩ := hr
    simp only [Res.settled, Option.some.injEq] at hx
    subst hx
    exact ⟨_, rfl, rfl, rfl⟩

/-- A frame's circuit, the environment's observations, return data and memory snapshots, with its
children's, the words the block's table gives its accesses (`CallTreeAcc.Tree.acc`), and its gas
words. -/
structure KeyFrame where
  feats : List Feature
  code : ByteArray
  key : FrameKey
  obs : Nat → U256
  rd : Nat → Bytes
  /-- The memory snapshots the instances of a frame of basic blocks enter on (`Env.mem`). -/
  mem : Nat → Nat → UInt8 := fun _ _ => 0
  msize : Nat → Nat := fun _ => 0
  words : BlockLog.Words := {}
  /-- The frame's part of the block's read/write table of memory, where its instances' memory
  accesses are records (`Seg.MemTable`). -/
  mtab : Seg.MemTable := {}
  /-- The frame's published gas words. -/
  gw : FrameGas := {}
  /-- The index of the call in the parent's tree that opens the frame (`CallTree.idx`): its parent
  reads the frame's statement for that call alone. -/
  call : Nat := 0

/-- The frame's circuits accept the published words: the path's key, or every instance's template
key. -/
def KeyFrame.Accepted (k : KeyFrame) : Prop :=
  match k.key with
  | .path sh pubIo => ∃ w, (pathKey k.feats k.code sh).Sat pubIo w
  | .segs stages => Seg.Accepted k.feats k.code stages

/-- The statement of a frame's circuit: it applies to a running frame whose gas left and refund
counter are the published entry gauge's, and the environment carries the frame's gas words. -/
noncomputable def KeyFrame.stmt (k : KeyFrame) : Frame.Running → Option (Tree × Env) := fun cr =>
  if cr.state.machine.gasLeft = k.gw.gauge0.gas ∧ cr.state.substate.refund = k.gw.gauge0.refund then
    ((match k.key with
      | .path sh pubIo => keyStmt k.feats k.code sh pubIo k.obs k.rd
      | .segs stages => Seg.segStmt k.feats k.code stages k.obs k.rd k.mem k.msize k.mtab) cr).map
      fun (p : Tree × Env) => (p.1, { p.2 with gas := k.gw.gas })
  else none

/-- **An accepted frame's statement is its frame's.** Who discharges `hk`: the verification of the
frame's proof against its path key, or of every instance's proof against its template's key. -/
theorem KeyFrame.stmt_sound {k : KeyFrame} (hk : k.Accepted) :
    ∀ cr t env, k.stmt cr = some (t, env) → (Res.of (Frame.run cr)).Agrees (t.run env (strip cr.state)) := by
  intro cr t env h
  unfold KeyFrame.stmt at h
  split at h
  · obtain ⟨⟨t0, env0⟩, h0, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [Tree.run_gas]
    obtain ⟨feats, code, key, obs, rd, mem, msize, words, mtab, gw, _⟩ := k
    cases key with
    | path sh pubIo => exact keyStmt_sound hk obs rd cr t0 env0 h0
    | segs stages => exact Seg.segStmt_sound hk obs rd mem msize mtab cr t0 env0 h0
  · cases h

/-- A frame's statement applies at its published gas given and refund counter. -/
theorem KeyFrame.stmt_gauge {k : KeyFrame} {cr : Frame.Running} {t : Tree} {env : Env}
    (h : k.stmt cr = some (t, env)) :
    cr.state.machine.gasLeft = k.gw.gauge0.gas ∧ cr.state.substate.refund = k.gw.gauge0.refund ∧
      env.gas = k.gw.gas := by
  unfold KeyFrame.stmt at h
  split at h
  · rename_i hg
    obtain ⟨⟨t0, env0⟩, _, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨_, rfl⟩ := he
    exact ⟨hg.1, hg.2, rfl⟩
  · cases h

/-- A path statement is read in its frame's context. -/
theorem keyStmt_env {feats : List Feature} {code : ByteArray} {sh : Shape} {pubIo : List (BitVec 64)}
    {obs : Nat → U256} {rd : Nat → Bytes} {cr : Frame.Running} {t : Tree} {env : Env}
    (h : keyStmt feats code sh pubIo obs rd cr = some (t, env)) : env.ctx = cr.context := by
  unfold keyStmt at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact (Env.withDefs_ctx _ _).1
    · cases h

/-- A frame's statement is read in its frame's context. -/
theorem keyFrame_env {k : KeyFrame} {cr : Frame.Running} {t : Tree} {env : Env}
    (h : k.stmt cr = some (t, env)) : env.ctx = cr.context := by
  unfold KeyFrame.stmt at h
  split at h
  · obtain ⟨⟨t0, env0⟩, h0, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨_, rfl⟩ := he
    obtain ⟨feats, code, key, obs, rd, mem, msize, words, mtab, gw, _⟩ := k
    cases key with
    | path sh pubIo => dsimp only at h0; exact (keyStmt_env h0 : env0.ctx = _)
    | segs stages => dsimp only at h0; exact (Seg.segStmt_env h0 : env0.ctx = _)
  · cases h

/-- A call tree of frame circuits (path templates or chains of basic-block instances). -/
inductive KeyTree where
  | node (k : KeyFrame) (kids : List KeyTree)

mutual
noncomputable def KeyTree.toCall : KeyTree → CallTree
  | .node k kids => .node k.call k.stmt (KeyTree.toCalls kids)
noncomputable def KeyTree.toCalls : List KeyTree → List CallTree
  | [] => []
  | k :: ks => k.toCall :: KeyTree.toCalls ks
end

mutual
/-- Every key of the tree is accepted. -/
def KeyTree.Accepted : KeyTree → Prop
  | .node k kids => k.Accepted ∧ KeyTree.AllAccepted kids
def KeyTree.AllAccepted : List KeyTree → Prop
  | [] => True
  | k :: ks => k.Accepted ∧ KeyTree.AllAccepted ks
end

mutual
theorem KeyTree.sound : ∀ T : KeyTree, T.Accepted → T.toCall.Sound
  | .node k kids, ⟨hk, hkids⟩ => by
    simp only [KeyTree.toCall, CallTree.Sound]
    exact ⟨KeyFrame.stmt_sound hk, KeyTree.allSound kids hkids⟩
theorem KeyTree.allSound : ∀ ks : List KeyTree, KeyTree.AllAccepted ks → CallTree.AllSound (KeyTree.toCalls ks)
  | [], _ => by simp only [KeyTree.toCalls, CallTree.AllSound]
  | k :: ks, ⟨hk, hks⟩ => by
    simp only [KeyTree.toCalls, CallTree.AllSound]
    exact ⟨KeyTree.sound k hk, KeyTree.allSound ks hks⟩
end

/-- **A transaction's frames, each a path template's accepted circuit or a chain of accepted
basic-block instances, linked through their call records.** For a call tree whose every key some
witness satisfies, every frame state at the root's
first instruction runs (Jaune's `Frame.run`) as the call tree's result: the root's tree with
each child's settled result taken from the child statement published for its call, where its
published words are the child's frame (recursively), precompile and codeless children from Jaune's entry, wherever that
result is not `off` (a child that no statement applies to, or an observed word that is not the
run's). Who discharges `hacc`: the verification of each frame's proof against its key. -/
theorem keyTree_sound (T : KeyTree) (hacc : T.Accepted) (cr : Frame.Running) (r : Res)
    (h : T.toCall.res cr = some r) : (Res.of (Frame.run cr)).Agrees r :=
  CallTree.res_sound T.toCall (KeyTree.sound T hacc) cr r h

/-! ## Where the result is not `off`

A path tree after `Tree.walk` has no guard and no branch; its run is `off` only at an observing
node whose word is not the environment's, or at a call whose child no statement settles.
`Tree.Observed` says, node by node along the run, that each observed word is the word Jaune's own
instruction returns on the state the tree has reached; then the run is not `off`
(`Tree.runWith_ne_off`), and a frame's run equals its call tree's result
(`keyTree_run_eq`). -/

/-- Along the run of `t` from `e` with children settled by `sub`: every guard holds, every observing
instruction (`eff`: `SLOAD` after a call, `BALANCE`, `EXTCODESIZE`, `EXTCODEHASH`, `SELFBALANCE`,
`TLOAD`, `TSTORE`, `GAS`, `RETURNDATASIZE`) returns the environment's words on the state reached,
every `EXTCODECOPY` copies the environment's bytes, and every call's child is settled by `sub` and
leaves the environment's status word and return data. -/
def Tree.Observed (sub : Nat → Frame → Option (Except Fault Frame.Result)) (env : Env) :
    Tree → Frame.State → Prop
  | .charge n k, e => n ≤ e.machine.gasLeft → k.Observed sub env (setGas e (e.machine.gasLeft - n))
  | .grow n sz rs k, e =>
    let c := n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))
    c ≤ e.machine.gasLeft → k.Observed sub env (setGas e (e.machine.gasLeft - c))
  | .sload key k, e => ∀ e', effStep env.ctx .sload [key.eval env] e = .ok e' → k.Observed sub env e'
  | .sstore key val k, e =>
    ∀ e', effStep env.ctx .sstore [key.eval env, val.eval env] e = .ok e' → k.Observed sub env e'
  | .log topics data k, e =>
    env.ctx.isStatic = false →
      k.Observed sub env (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), data.bytes env⟩)
  | .branch c nz z, e => if c.eval env = 0 then z.Observed sub env e else nz.Observed sub env e
  | .guard c d k, e => decide (c.eval env ≠ 0) = d ∧ k.Observed sub env e
  | .eff op args out k, e =>
    ∀ e' outs, effRun env.ctx op (args.map (·.eval env)) e = .ok (e', outs) →
      outs = out.map env.obs ∧ k.Observed sub env e'
  | .extcopy args msize j k, e =>
    let vs := args.map (·.eval env)
    ∀ s, PlainOp.stepCore 0 env.ctx (bareCall e vs (msize.eval env) 0 []) .extcodecopy = .ok s →
      (s.machine.memory.data.sliceD (vs.getD 1 0).toNat (vs.getD 3 0).toNat 0 = env.rd j ∧
        (env.rd j).length = (vs.getD 3 0).toNat) ∧ k.Observed sub env (strip s)
  | .call op args msize input i n k, e =>
    let vs := args.map (·.eval env)
    let after : Frame.State → Prop := fun s =>
      (s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧ (env.rd i).length < W ∧
        min (callArg op vs 3) (env.rd i).length = n) ∧ k.Observed sub env (strip s)
    match MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0) (input.bytes env)) op with
    | .done (.error _) => True
    | .done (.ok s) => after s
    | .spawn child p =>
      ∃ x, sub i child = some x ∧ ∀ s, resumeCaller env.ctx.block.rules child p x = .ok s → after s
  | .growR n w b len sz rs k, e =>
    let c := n + w * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))
    c ≤ e.machine.gasLeft → k.Observed sub env (setGas e (e.machine.gasLeft - c))
  | .logR topics h x l k, e =>
    env.ctx.isStatic = false →
      k.Observed sub env (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), Mem.range env h x l⟩)
  | .callR op args msize h i k, e =>
    let vs := args.map (·.eval env)
    let after : Frame.State → Prop := fun s =>
      (s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧ (env.rd i).length < W) ∧
        k.Observed sub env (strip s)
    match MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0)
        ((List.range (callArg op vs 1)).map fun q => h.byte env (callArg op vs 0 + q))) op with
    | .done (.error _) => True
    | .done (.ok s) => after s
    | .spawn child p =>
      ∃ x, sub i child = some x ∧ ∀ s, resumeCaller env.ctx.block.rules child p x = .ok s → after s
  | .ret _ _, _ | .revert _ _, _ | .stop, _ | .selfdestruct _ _, _ | .invalid, _ => True
  | .retR _ _ _, _ | .revertR _ _ _, _ => True

/-- **Observed runs are not `off`.** -/
theorem Tree.runWith_ne_off (sub : Nat → Frame → Option (Except Fault Frame.Result)) (env : Env) :
    ∀ (t : Tree) (e : Frame.State), t.Observed sub env e → t.runWith sub env e ≠ .off := by
  intro t
  induction t with
  | charge n k ih =>
    intro e ho
    simp only [Tree.runWith]
    split
    · rename_i hn; exact ih _ (ho hn)
    · exact fun h => by cases h
  | grow n sz rs k ih =>
    intro e ho
    simp only [Tree.runWith]
    split
    · rename_i hn; exact ih _ (ho hn)
    · exact fun h => by cases h
  | sload key k ih =>
    intro e ho
    simp only [Tree.runWith]
    split
    · rename_i e' he; exact ih _ (ho e' he)
    · exact fun h => by cases h
  | sstore key v k ih =>
    intro e ho
    simp only [Tree.runWith]
    split
    · rename_i e' he; exact ih _ (ho e' he)
    · exact fun h => by cases h
  | log ts d k ih =>
    intro e ho
    simp only [Tree.runWith]
    split
    · exact fun h => by cases h
    · rename_i hs; exact ih _ (ho (by simpa using hs))
  | branch c nz z ihnz ihz =>
    intro e ho
    simp only [Tree.Observed] at ho
    simp only [Tree.runWith]
    split
    · rename_i h0; rw [if_pos h0] at ho; exact ihz _ ho
    · rename_i h0; rw [if_neg h0] at ho; exact ihnz _ ho
  | guard c d k ih =>
    intro e ho
    simp only [Tree.runWith]
    rw [if_pos ho.1]
    exact ih _ ho.2
  | eff op args out k ih =>
    intro e ho
    simp only [Tree.runWith]
    split
    · exact fun h => by cases h
    · rename_i e' outs he
      obtain ⟨hout, hk⟩ := ho e' outs he
      rw [if_pos hout]
      exact ih _ hk
  | extcopy args msize j k ih =>
    intro e ho
    simp only [Tree.runWith]
    split
    · exact fun h => by cases h
    · rename_i s hs
      obtain ⟨hc, hk⟩ := ho s hs
      rw [if_pos hc]
      exact ih _ hk
  | call op args msize input i n k ih =>
    intro e ho
    simp only [Tree.Observed] at ho
    simp only [Tree.runWith]
    generalize MessageOp.step env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env)
      (callArg op (args.map (·.eval env)) 0) (input.bytes env)) op = o at ho ⊢
    rcases o with (_ | s) | ⟨child, p⟩
    · exact fun h => by cases h
    · obtain ⟨hc, hk⟩ := ho
      dsimp only
      rw [if_pos hc]
      exact ih _ hk
    · obtain ⟨x, hx, hres⟩ := ho
      dsimp only
      rw [hx]
      dsimp only
      cases hr : resumeCaller env.ctx.block.rules child p x with
      | error out => exact Res.of_ne_off out
      | ok s =>
        dsimp only
        obtain ⟨hc, hk⟩ := hres s hr
        rw [if_pos hc]
        exact ih _ hk
  | ret _ _ => intro _ _ h; cases h
  | revert _ _ => intro _ _ h; cases h
  | stop => intro _ _ h; cases h
  | selfdestruct _ _ => intro _ _ h; exact Res.of_ne_off _ h
  | invalid => intro _ _ h; cases h
  | growR n w b len sz rs k ih =>
    intro e ho
    simp only [Tree.runWith]
    split
    · rename_i hn; exact ih _ (ho hn)
    · exact fun h => by cases h
  | logR ts hm x l k ih =>
    intro e ho
    simp only [Tree.runWith]
    split
    · exact fun h => by cases h
    · rename_i hs; exact ih _ (ho (by simpa using hs))
  | callR op args msize hm i k ih =>
    intro e ho
    simp only [Tree.Observed] at ho
    simp only [Tree.runWith]
    generalize MessageOp.step env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env)
      (callArg op (args.map (·.eval env)) 0) ((List.range (callArg op (args.map (·.eval env)) 1)).map
        fun q => hm.byte env (callArg op (args.map (·.eval env)) 0 + q))) op = o at ho ⊢
    rcases o with (_ | s) | ⟨child, p⟩
    · exact fun h => by cases h
    · obtain ⟨hc, hk⟩ := ho
      dsimp only
      rw [if_pos hc]
      exact ih _ hk
    · obtain ⟨x, hx, hres⟩ := ho
      dsimp only
      rw [hx]
      dsimp only
      cases hr : resumeCaller env.ctx.block.rules child p x with
      | error out => exact Res.of_ne_off out
      | ok s =>
        dsimp only
        obtain ⟨hc, hk⟩ := hres s hr
        rw [if_pos hc]
        exact ih _ hk
  | retR _ _ _ => intro _ _ h; cases h
  | revertR _ _ _ => intro _ _ h; cases h

/-- **A transaction's root frame equals its call tree's result.** For a call tree of accepted keys
whose root statement applies to the frame with tree `t` and environment `env`, if along the
linked run every observed word is the word Jaune's instruction returns on the state reached and
every call's child is settled by its statement (`Tree.Observed` with the children's results),
Jaune's `Frame.run` of the frame is that result: the root's path tree run with the children's
results, a function of the published words, the trees and the world the run reads, in which no
`Frame.run` occurs.

Who discharges what: `hacc`, the verification of every frame's proof against its key; `hst`, that
the root's statement applies (the root's published words are the transaction's call: its call
data, caller, value, context words and the target's storage at entry); `hobs`, per node of the
linked run: an `eff` node's words are the reached state's (`SLOAD` and `TLOAD`: the storage table
at that point of the transaction; `BALANCE`, `EXTCODESIZE`, `EXTCODEHASH`, `SELFBALANCE`: the
account table; `GAS`: the charges of the path; `RETURNDATASIZE`: the last call's record), an
`extcopy` node's bytes are the opened code's, and a `call` node's child is settled by the child
statement whose published words are its frame's (its call record) with the status word and
return data the child's circuit publishes. -/
theorem keyTree_run_eq (T : KeyTree) (hacc : T.Accepted) (cr : Frame.Running) {t : Tree} {env : Env}
    (hst : (match T with | .node k _ => k.stmt) cr = some (t, env))
    (hobs : t.Observed (CallTree.sub (match T with | .node _ kids => KeyTree.toCalls kids)) env
      (strip cr.state)) :
    Res.of (Frame.run cr) =
      t.runWith (CallTree.sub (match T with | .node _ kids => KeyTree.toCalls kids)) env (strip cr.state) := by
  obtain ⟨k, kids⟩ := T
  have hres : (KeyTree.node k kids).toCall.res cr =
      some (t.runWith (CallTree.sub (KeyTree.toCalls kids)) env (strip cr.state)) := by
    simp only [KeyTree.toCall]
    rw [CallTree.res_node]
    simp only at hst
    rw [hst]
    rfl
  exact (keyTree_sound _ hacc cr _ hres).eq (Tree.runWith_ne_off _ env t _ hobs)

#assert_std_axioms CallTree.Sound.kids CallTree.res_sound CallTree.resAt_sound keyStmt_sound KeyFrame.stmt_sound KeyFrame.stmt_gauge keyFrame_env KeyTree.sound keyTree_sound Tree.runWith_ne_off
  FrameGas.res FrameEnd.settled
  keyTree_run_eq

end Dreggference.Evm.Sym
