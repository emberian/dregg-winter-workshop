-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SegInst

/-!
# A frame as a chain of basic-block instances

A receiver holds, for one frame, the code, the fork's extensions and a list of stages (`Stage`):
each the start pc of an executed basic block, the atom base the instance is read at, the depth of
the frame's stack at the block, the instance's public words, and how the block hands the frame to
the next (`Handoff`: the next block follows the cut, or the cut is a `JUMP`, or a `JUMPI` that
jumps or falls through). Each stage is an accepted instance of its template `segKey feats code
start` (`segKey_inst`); the templates are a function of the code and the start pc alone.

`chain_cont`: when the receiver's checks hold (`SegChain`) and every instance's memory records hold
(`MemsOk`), the composed tree (`chainTree`: each instance's tree before its cut, the jump node, the
next instance's tree, and the last instance's tree that ends the frame) describes the frame's run
from the first stage's entry. The frame statement built on it, with `MemsOk` discharged by the
frame's read/write table, is `SegFrame` (`chain_run`, `segStmt`).

What the receiver checks and who discharges it (`SegChain`):
* `Accepted` (apart from `SegChain`): the proof of each instance verifies against its template's key.
* `Inst.rest`: each instance's published words, read in the frame's environment at its base
  (`KeyRest` under `env.comap (base + ·)`): its atoms, storage reads, call data records and
  definitions. Its memory records (`MemsHold`, the rest of `KeyHyp`) are `MemsOk`, which the
  frame's read/write table discharges (`Seg.chain_mems`).
* `Inst.deep`, `Inst.room`, `Link.code`, `Link.len`: the code table and the stages' pcs and depths,
  which the receiver computes (`Handoff.codeOk`: the instruction at the cut, `jumpOk` of the code's
  table for a jump target, the fall-through pc).
* `Link.hand`: the jump target is the word at the top of the cut's stack and a `JUMPI` condition the
  word below it, each read through the template's route map (`routeAt`): a literal of the code, a
  handed-in word (its own link), or a word the instance published (`cutPub`). The receiver compares
  it with the next stage's start pc, and the condition with zero.
* `Link.words`: the batch's links: the next instance's handed-in words are the words the route map
  names at the positions below the jump's operands.
* `Link.mem`, `Link.size`: the read/write table: the next instance's entry snapshot is the memory
  at the cut (the template's memory term at the instance's base) and its size.
* `Link.rd`: the next instance's entry return data `env.rd base'` is the return data the cut names
  (`SymState.rd` of the template's cut, a function of the code: the instance's own entry return
  data, or the return data of a call it made), which the receiver sets in the frame's environment.
-/

namespace Dreggference.Evm.Seg

open Jaune Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-- How a block's cut hands the frame to the next block. -/
inductive Handoff where
  /-- The next block starts at the cut (a `JUMPDEST` after the block). -/
  | fall
  /-- The cut is a `JUMP`; the next block starts at its target. -/
  | jump
  /-- The cut is a `JUMPI` that jumps (`true`) or falls through. -/
  | jumpi (taken : Bool)
  deriving DecidableEq, Repr

/-- The words the hand-off takes from the stack. -/
def Handoff.drop : Handoff → Nat
  | .fall => 0
  | .jump => 1
  | .jumpi _ => 2

/-- The hand-off's node in the composed tree: the jump's charge. -/
def Handoff.node : Handoff → Tree → Tree
  | .fall => id
  | .jump => .charge Gas.mid
  | .jumpi _ => .charge Gas.high

/-- The instruction at `pc` is the jump `j`. -/
def isJump (getOp : Nat → Option Jaune.Op) (pc : Nat) (j : JumpOp) : Bool :=
  match getOp pc, j with
  | some (.jump .jump), .jump => true
  | some (.jump .jumpi), .jumpi => true
  | _, _ => false

theorem isJump_eq {getOp : Nat → Option Jaune.Op} {pc : Nat} {j : JumpOp} (h : isJump getOp pc j = true) :
    getOp pc = some (.jump j) := by
  unfold isJump at h
  split at h <;> first | assumption | cases h

/-- **What the code says of a hand-off** from the cut at `pc` to the block at `next`: the next block
follows the cut; or the instruction at the cut is the jump and, where it jumps, the code's table
accepts the target. -/
def Handoff.codeOk (getOp : Nat → Option Jaune.Op) (jumpOk : Nat → Bool) (pc next : Nat) : Handoff → Bool
  | .fall => next == pc
  | .jump => isJump getOp pc .jump && jumpOk next && decide (next < W)
  | .jumpi true => isJump getOp pc .jumpi && jumpOk next && decide (next < W)
  | .jumpi false => isJump getOp pc .jumpi && next == pc + 1

/-- **What the words say of a hand-off**, with `w j` the word at position `j` of the cut's stack:
the jump target is `next`; a `JUMPI` condition is nonzero where it jumps and zero where it falls
through. -/
def Handoff.Words (w : Nat → U256) (next : Nat) : Handoff → Prop
  | .fall => True
  | .jump => w 0 = next.toU256
  | .jumpi true => w 0 = next.toU256 ∧ w 1 ≠ 0
  | .jumpi false => w 1 = 0

/-- **The hand-off from a cut to the next instance's entry.** The cut `σ` of an instance lifted at
`depth` with atoms from `b`, with `kk` deeper entry words below it, followed by the hand-off's node
and any tree `k` that describes the run from the next instance's entry, describes the run. Who
discharges: `hc` the code's table; `hcode` and `hlen` the receiver's computation from the code and
the stages; `hpub` `segKey_inst`'s outputs; `hw` the receiver's comparison of the route words with
the target and zero; `hwords` the batch's links; `hmem` and `hsize` the read/write table; `hrd` the
return data link. -/
theorem hand_cont {env : Env} {getOp : Nat → Option Jaune.Op} {jumpOk : Nat → Bool}
    (hc : Reads env.ctx.code getOp jumpOk) {σ : SymState} {b depth kk : Nat} {hand : Handoff}
    {b' start' d' : Nat} {pub : Nat → U256} {k : Tree}
    (hcode : hand.codeOk getOp jumpOk σ.pc start' = true)
    (hlen : σ.stack.length + kk = hand.drop + d')
    (hpub : ∀ i e, (pubWords b depth σ.stack)[i]? = some e → pub i = e.eval env)
    (hw : hand.Words (fun j => (routeAt b depth σ j).eval env b pub) start')
    (hwords : ∀ j, j < d' → env.obs (b' + j) = (routeAt b depth σ (hand.drop + j)).eval env b pub)
    (hmem : env.mem b' = σ.mem.byte env) (hsize : env.msize b' = σ.msize.eval env)
    (hrd : ∃ j, σ.rd = some j ∧ env.rd b' = env.rd j)
    (hk : Cont env (segEntryAt b' start' d') k) :
    Cont env (σ.extend (extAtoms b depth kk)) (hand.node k) := by
  have hL : (σ.stack ++ extAtoms b depth kk).length = hand.drop + d' := by
    simp [extAtoms, hlen]
  have hword := fun j hj => route_eval (k := kk) env hpub j hj
  have link : ∀ (σx : SymState), σx.stack = (σ.stack ++ extAtoms b depth kk).drop hand.drop →
      σx.mem = σ.mem → σx.msize = σ.msize → σx.rd = σ.rd → ∀ s, Match env σx s →
      Match env (segEntryAt b' start' d') s :=
    fun σx hx hxm hxs hxr s hm =>
      link_drop hlen hx hpub hwords (hxm ▸ hmem) (hxs ▸ hsize) (hxr ▸ hrd) hm
  cases hand with
  | fall =>
    have hpc : start' = σ.pc := by simpa [Handoff.codeOk] using hcode
    exact Cont.of_match hpc (link _ (by simp [SymState.extend, Handoff.drop]) rfl rfl rfl) hk
  | jump =>
    simp only [Handoff.codeOk, Bool.and_eq_true, decide_eq_true_eq] at hcode
    obtain ⟨⟨hop, hj⟩, hW⟩ := hcode
    have hat : JumpOp.At env.ctx.code σ.pc .jump := by
      rw [JumpOp.At, ← hc.getOp]; exact isJump_eq hop
    obtain ⟨dx, rest, hst⟩ : ∃ dx rest, σ.stack ++ extAtoms b depth kk = dx :: rest := by
      cases h : σ.stack ++ extAtoms b depth kk with
      | nil => rw [h] at hL; change _ = 1 + d' at hL; simp at hL <;> omega
      | cons dx rest => exact ⟨dx, rest, rfl⟩
    have hd : dx.eval env = Nat.toU256 start' := by
      have h0 := hword 0 (by rw [hL]; simp only [Handoff.drop]; omega)
      simp only [hst, List.getElem_cons_zero] at h0
      rw [h0]; exact hw
    have hjd : jumpable env.ctx.code (start' % W) = true := by
      rw [Nat.mod_eq_of_lt hW]; exact hc.jump _ hj
    intro s hm
    refine jump_cont hat (σ := σ.extend (extAtoms b depth kk)) hst hm.len hd hjd ?_ s hm
    rw [Nat.mod_eq_of_lt hW]
    have hlink : ∀ P s, Match env { σ.extend (extAtoms b depth kk) with pc := P, stack := rest } s →
        Match env (segEntryAt b' start' d') s := fun P => link _ (by simp [hst, Handoff.drop]) rfl rfl rfl
    exact Cont.of_match (σ' := segEntryAt b' start' d') rfl (hlink _) hk
  | jumpi taken =>
    obtain ⟨dx, c, rest, hst⟩ : ∃ dx c rest, σ.stack ++ extAtoms b depth kk = dx :: c :: rest := by
      cases h : σ.stack ++ extAtoms b depth kk with
      | nil => rw [h] at hL; change _ = 2 + d' at hL; simp at hL <;> omega
      | cons dx r =>
        cases r with
        | nil => rw [h] at hL; change _ = 2 + d' at hL; simp at hL <;> omega
        | cons c rest => exact ⟨dx, c, rest, rfl⟩
    have hdx : dx.eval env = (routeAt b depth σ 0).eval env b pub := by
      have h0 := hword 0 (by rw [hL]; simp only [Handoff.drop]; omega)
      simpa only [hst, List.getElem_cons_zero] using h0
    have hcx : c.eval env = (routeAt b depth σ 1).eval env b pub := by
      have h1 := hword 1 (by rw [hL]; simp only [Handoff.drop]; omega)
      simpa only [hst, List.getElem_cons_succ, List.getElem_cons_zero] using h1
    have hlink : ∀ P s, Match env { σ.extend (extAtoms b depth kk) with pc := P, stack := rest } s →
        Match env (segEntryAt b' start' d') s := fun P => link _ (by simp [hst, Handoff.drop]) rfl rfl rfl
    cases taken with
    | true =>
      simp only [Handoff.codeOk, Bool.and_eq_true, decide_eq_true_eq] at hcode
      obtain ⟨⟨hop, hj⟩, hW⟩ := hcode
      obtain ⟨h0, h1⟩ := hw
      have hat : JumpOp.At env.ctx.code σ.pc .jumpi := by
        rw [JumpOp.At, ← hc.getOp]; exact isJump_eq hop
      intro s hm
      refine jumpi_cont hat (σ := σ.extend (extAtoms b depth kk)) hst hm.len (b := true)
        (by rw [hcx]; simpa using h1) (d := start')
        (fun _ => ⟨by rw [hdx]; exact h0, by rw [Nat.mod_eq_of_lt hW]; exact hc.jump _ hj⟩) ?_ s hm
      simp only [ite_true, Nat.mod_eq_of_lt hW]
      exact Cont.of_match (σ' := segEntryAt b' start' d') rfl (hlink _) hk
    | false =>
      simp only [Handoff.codeOk, Bool.and_eq_true, beq_iff_eq] at hcode
      obtain ⟨hop, hpc⟩ := hcode
      have hat : JumpOp.At env.ctx.code σ.pc .jumpi := by
        rw [JumpOp.At, ← hc.getOp]; exact isJump_eq hop
      intro s hm
      refine jumpi_cont hat (σ := σ.extend (extAtoms b depth kk)) hst hm.len (b := false)
        (by rw [hcx]; simpa [Handoff.Words] using hw) (d := 0) (fun h => by cases h) ?_ s hm
      simp only [Bool.false_eq_true, ite_false]
      exact Cont.of_match (show start' = σ.pc + 1 from hpc) (hlink _) hk

/-! ## The words an instance publishes at its cut -/

theorem length_flatMap_pair (l : List (Expr × Expr)) :
    (l.flatMap fun (k, v) => [k, v]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]; omega

/-- The published word `i` of the computed stack words of an instance at its cut: output
`2 * (number of storage writes) + i` of its plan (`segPlan_outs_cut`). -/
def cutPub (p : SegPlan) (pubIo : List (BitVec 64)) (i : Nat) : U256 :=
  Nat.toU256 (pubNat pubIo (p.spec.nb + 2 * p.spec.nl + 2 * p.path.allWrites.length + i))

/-- **The computed stack words at an instance's cut are its published words.** -/
theorem cutPub_eval {feats : List Feature} {code : ByteArray} {start : Nat} {ex : Extent} {sp : MemShape} {p : SegPlan}
    {st : Stuck} (hp : segPlan feats code start ex sp = some p) (hc : p.cut = some st)
    {pubIo : List (BitVec 64)} {env : Env} {b : Nat}
    (hout : ∀ j e, p.spec.outs[j]? = some e →
      pubNat pubIo (p.spec.nb + 2 * p.spec.nl + j) = ((e.rename (b + ·)).eval env).toNat) :
    ∀ i e, (pubWords b p.depth (st.state.rename (b + ·)).stack)[i]? = some e →
      cutPub p pubIo i = e.eval env := by
  intro i e he
  simp only [SymState.rename, pubWords_rename, List.getElem?_map] at he
  cases h0 : (pubWords 0 p.depth st.state.stack)[i]? with
  | none => rw [h0] at he; cases he
  | some e0 =>
    rw [h0] at he
    simp only [Option.map_some, Option.some.injEq] at he
    subst he
    have hout' := hout (2 * p.path.allWrites.length + i) e0 (by
      rw [segPlan_outs_cut hp hc, List.getElem?_append_right (by rw [length_flatMap_pair]; omega),
        length_flatMap_pair, Nat.add_sub_cancel_left, segOuts,
        List.getElem?_append_left (List.getElem?_eq_some_iff.1 h0).1]
      exact h0)
    unfold cutPub
    rw [show p.spec.nb + 2 * p.spec.nl + 2 * p.path.allWrites.length + i =
        p.spec.nb + 2 * p.spec.nl + (2 * p.path.allWrites.length + i) by omega, hout', toU256_toNat]

/-! ## The chain -/

/-- One executed basic block of a frame, as the receiver holds it. -/
structure Stage where
  /-- The block's start pc (the template's key with the code). -/
  start : Nat
  /-- The atom base the instance is read at (`segEntryAt base`): its handed-in words are
  `obs (base + j)`, its entry memory the snapshot `base`. -/
  base : Nat
  /-- The frame's stack depth at the block. -/
  depth : Nat
  /-- The instance's public words. -/
  pubIo : List (BitVec 64)
  /-- How the block hands the frame to the next (unused for the last block). -/
  hand : Handoff := .fall
  /-- How far the instance's template goes from `start` (`Extent`: a basic block, or a region past `JUMPI`s). -/
  ext : Extent
  /-- The instance's shape: its template's variant for the offsets of its computed memory bases
  (`MemShape`, `segPlan`). -/
  shape : MemShape := []

/-- Every instance's public words have a witness of its template's path circuit (`segPath`): a
proof of the instance against its template's key gives one (`segPath_of_key`), and so does a proof
of a stack of the template's instances (`SegStack.stack_sat`). -/
def Accepted (feats : List Feature) (code : ByteArray) (ss : List Stage) : Prop :=
  ∀ s ∈ ss, ∃ w, (segPath feats code s.start s.ext s.shape).Sat s.pubIo w

/-- What the receiver checks of one instance's words and depth. -/
structure Inst (feats : List Feature) (code : ByteArray) (env : Env) (s : Stage) (p : SegPlan) : Prop where
  /-- The instance's published words, read in the frame's environment at its base, but for its
  memory records, which the frame's read/write table discharges (`chain_mems`). -/
  rest : KeyRest p.spec s.pubIo (env.comap (s.base + ·))
  /-- The frame's stack at the block holds the words the block reaches. -/
  deep : p.depth ≤ s.depth
  /-- And leaves room for the region's words. -/
  room : s.depth + s.ext.span.size ≤ 1024

/-- What the receiver checks of the hand-off from stage `s` (plan `p`, the template's cut `st`)
to stage `s'`. -/
structure Link (code : ByteArray) (env : Env) (s s' : Stage) (p : SegPlan) (st : Stuck) : Prop where
  /-- The code: the instruction at the cut and the next start pc. -/
  code : s.hand.codeOk (codeTable code).getOp (codeTable code).jumpOk st.state.pc s'.start = true
  /-- The depths: the cut's stack, less the jump's operands, is the next block's entry stack. -/
  len : st.state.stack.length + (s.depth - p.depth) = s.hand.drop + s'.depth
  /-- The jump's target and condition words, through the route map. -/
  hand : s.hand.Words (fun j => (routeAt 0 p.depth st.state j).eval env s.base (cutPub p s.pubIo)) s'.start
  /-- The batch's links: the next instance's handed-in words are the cut's words below the jump's
  operands, through the route map. -/
  words : ∀ j, j < s'.depth →
    env.obs (s'.base + j) = (routeAt 0 p.depth st.state (s.hand.drop + j)).eval env s.base (cutPub p s.pubIo)
  /-- The read/write table: the next instance's entry memory is the memory at the cut. -/
  mem : env.mem s'.base = st.state.mem.byte (env.comap (s.base + ·))
  /-- And its size. -/
  size : env.msize s'.base = st.state.msize.eval (env.comap (s.base + ·))
  /-- The next instance's entry return data is the return data the cut names. -/
  rd : ∃ j, st.state.rd = some j ∧ env.rd s'.base = env.rd (s.base + j)

/-- **The receiver's checks of a frame of instances**: every stage's instance, every hand-off, and
the last block ends the frame. -/
def SegChain (feats : List Feature) (code : ByteArray) (env : Env) : List Stage → Prop
  | [] => False
  | [s] => ∃ p, segPlan feats code s.start s.ext s.shape = some p ∧ Inst feats code env s p ∧ p.cut = none
  | s :: s' :: rest => ∃ p, segPlan feats code s.start s.ext s.shape = some p ∧ Inst feats code env s p ∧
      ∃ st, p.cut = some st ∧ Link code env s s' p st ∧ SegChain feats code env (s' :: rest)

/-- `chainTree` over a lift configuration, a code table and the templates' plans by start pc, each
computed once for the code. -/
def chainTreeOf (cfg : Cfg) (c : Code) (plan : Nat → Extent → MemShape → Option SegPlan) : List Stage → Option Tree
  | [] => none
  | [s] =>
    match plan s.start s.ext s.shape with
    | some p =>
      match segLiftAt cfg c.getOp c.jumpOk s.base s.start p.depth s.ext.span with
      | .ok t => some t
      | .error _ => none
    | none => none
  | s :: s' :: rest =>
    match plan s.start s.ext s.shape, chainTreeOf cfg c plan (s' :: rest) with
    | some p, some k =>
      match segLiftAt cfg c.getOp c.jumpOk s.base s.start p.depth s.ext.span with
      | .error st' => some (st'.pre (s.hand.node k))
      | .ok _ => none
    | _, _ => none

/-- **The composed tree** of a frame of instances: each instance's tree before its cut (its lift at
its base), the hand-off's node, then the rest; the last instance's tree, lifted at its base. -/
def chainTree (feats : List Feature) (code : ByteArray) : List Stage → Option Tree :=
  chainTreeOf (keyCfg feats code) (codeTable code) (segPlan feats code)

/-- Every instance's memory records and range requests hold: each published entry memory word is
its snapshot's word (`MemsHold`), each request answer the hash of its range (`ReqsHold`). The frame's read/write table gives it for a frame entered with an empty memory
(`chain_mems`, `SegFrame.chain_run`). -/
def MemsOk (feats : List Feature) (code : ByteArray) (env : Env) (ss : List Stage) : Prop :=
  ∀ s ∈ ss, ∀ p, segPlan feats code s.start s.ext s.shape = some p →
    MemsHold p.spec s.pubIo (env.comap (s.base + ·)) ∧ ReqsHold p.spec s.pubIo (env.comap (s.base + ·))

/-- **A chain of instances describes the frame's run from its first entry.** For every environment
of a frame that runs `code` at a fork with `feats`, if the receiver's checks hold (`SegChain`; who
discharges each is in the module doc) and every instance's memory records hold (`MemsOk`, from the
frame's read/write table), the composed tree describes the run from the first stage's instance
entry. -/
theorem chain_cont {feats : List Feature} {code : ByteArray} {env : Env} (hcode : env.ctx.code = code)
    (hf : ∀ f ∈ feats, f.get env.ctx.block.rules.opcodes = true) :
    ∀ (rest : List Stage) (s : Stage) (t : Tree), Accepted feats code (s :: rest) →
      SegChain feats code env (s :: rest) → MemsOk feats code env (s :: rest) →
      chainTree feats code (s :: rest) = some t → Cont env (segEntryAt s.base s.start s.depth) t
  | [], s, t, hacc, h, hms, ht => by
    obtain ⟨p, hp, hi, hcut⟩ := h
    obtain ⟨w, hsat⟩ := hacc s List.mem_cons_self
    obtain ⟨p', hp', -, hall⟩ := segKey_inst hsat
    rw [hp, Option.some.injEq] at hp'
    subst hp'
    have hc := (hall s.base env hcode hf (hi.rest.hyp (hms s List.mem_cons_self p hp).1 (hms s List.mem_cons_self p hp).2)).2
    rw [hcut] at hc
    simp only [chainTree, chainTreeOf, hp, hc.1, Option.some.injEq] at ht
    subst ht
    have h2 := hc.2 (s.depth - p.depth) (by have := hi.deep; have := hi.room; omega)
    rwa [Nat.add_sub_cancel' hi.deep] at h2
  | s' :: rest, s, t, hacc, h, hms, ht => by
    obtain ⟨p, hp, hi, st, hcut, hl, hrest⟩ := h
    obtain ⟨w, hsat⟩ := hacc s List.mem_cons_self
    obtain ⟨p', hp', -, hall⟩ := segKey_inst hsat
    rw [hp, Option.some.injEq] at hp'
    subst hp'
    obtain ⟨hout, hc⟩ := hall s.base env hcode hf (hi.rest.hyp (hms s List.mem_cons_self p hp).1 (hms s List.mem_cons_self p hp).2)
    rw [hcut] at hc
    obtain ⟨st', hst', hs', -, hcont⟩ := hc
    cases hk : chainTreeOf (keyCfg feats code) (codeTable code) (segPlan feats code) (s' :: rest) with
    | none => simp [chainTree, chainTreeOf, hp, hk] at ht
    | some k =>
      simp only [chainTree, chainTreeOf, hp, hk, hst', Option.some.injEq] at ht
      subst ht
      have hrd : Reads env.ctx.code (codeTable code).getOp (codeTable code).jumpOk :=
        hcode ▸ codeTable_reads env.ctx.code
      have hpub := cutPub_eval hp hcut hout
      rw [← hs'] at hpub
      have hroute : ∀ j, routeAt s.base p.depth st'.state j = routeAt 0 p.depth st.state j := by
        intro j; rw [hs', routeAt_rename]
      have hh := hand_cont (σ := st'.state) (b := s.base) (depth := p.depth) (kk := s.depth - p.depth)
        (hand := s.hand) (k := k) hrd (by rw [hs']; exact hl.code)
        (by rw [hs']; simpa [SymState.rename] using hl.len) hpub
        (by simp only [hroute]; exact hl.hand)
        (by simp only [hroute]; exact hl.words)
        (by rw [hs']; show _ = (st.state.mem.rename _).byte env; rw [Mem.byte_rename]; exact hl.mem)
        (by rw [hs']; show _ = (st.state.msize.rename _).eval env; rw [Size.eval_rename]; exact hl.size)
        (by
          obtain ⟨j, hj, he⟩ := hl.rd
          exact ⟨s.base + j, by rw [hs']; simp [SymState.rename, hj], he⟩)
        (chain_cont hcode hf rest s' k (fun x hx => hacc x (List.mem_cons_of_mem _ hx)) hrest
          (fun x hx => hms x (List.mem_cons_of_mem _ hx)) hk)
      have h2 := hcont (s.depth - p.depth) (by have := hi.deep; have := hi.room; omega) _ hh
      rwa [Nat.add_sub_cancel' hi.deep] at h2

#assert_std_axioms hand_cont cutPub_eval chain_cont

end Dreggference.Evm.Seg
