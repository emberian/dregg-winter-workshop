-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.LowerExpr
import Dreggference.Evm.SymPath

/-!
# One path of a lifted contract as a word circuit

`lowerPath` builds the circuit of one path of a lifted tree. Its public words are, four per
256-bit word, in sections in this order (`PathSpec.offAtoms` and the offsets after it):

* atoms, `nb` of them: call data words, context words, the words observed from state-reading
  instructions and calls, return data sizes and words (`plan.base`);
* record keys, `nl`: the recipient's storage keys the path touches, every `SLOAD` and `SSTORE`
  key first in path order (`plan.loads`);
* record reads, `nl`: the storage word at each record key at entry;
* outputs, `outs.length`: each write's key and value in order, then the returned words;
* record writes, `fins.length`: the storage word at each record key after the path's writes
  (`fins`, the final store read at the key; the entry word where the path does not write it);
* call data record bases, `nc`: for each call data word the path reads at a computed offset
  (`Expr.arg b o` with `b` not a literal, `plan.cds`), the value of `b`;
* call data record words, `nc`: the call data's 32 bytes from that base plus `o`;
* entry memory record addresses, `nm`: for each memory word the path reads from a segment's entry
  memory (`Mem.entry`, `plan.mems`), its address, a multiple of 32 (`PathSpec.nmb`);
* entry memory record words, `nm`: the entry memory's 32 bytes from that address.

So record `j` is (key, word at entry, word after the path) at words `nb + j`, `nb + nl + j` and
`nb + 2 nl + outs.length + j`: one record per touched key, which is the form the block's
read/write table takes (`BlockTable.Rec`). Two records whose keys are equal in a run have equal
reads and equal writes (they read one function at one key).

The circuit computes every Keccak-256 the path needs, checks each storage key it publishes
against the key the path reads, checks every branch condition and guard the path takes, and
checks that each published output and record write is what the path computes.

A guard `obs i = e` for an observation `i` that no instruction of the path binds is the
lifter's way of naming a shared subterm (`PathSpec.defs`): the circuit lowers `e` once and uses
its limbs wherever `obs i` occurs; `obs i` is an internal wire, not a published word, and the
guard needs no row.

`lowerPath_sound`: for every environment whose atoms are the published atom words, whose storage
holds the published storage words at the published keys, and in which each defined observation
is its definition's value, the path's remaining conditions hold, the published keys are the
keys the path reads, and the published outputs are the path's writes and returned words.

Call data at a computed offset (`arg` or `cd` whose base is not a literal) is a read of the
call's read-only data, published as a record (base, word) beside the storage records: the circuit
checks the published base against the base it computes (`argW`), and the receiver checks the word
against the frame's call data (`CdsHold`, as it checks storage reads against the pre-state).

The atoms are the call data words, the context words, the observed words, the return data
sizes and the return data words (`.word (.rd j o 32 .nil)`): call data and return data bytes the
path reads are read out of these words. Planning the atoms and entry reads (`Expr.planS`) visits each distinct node once: a node already
visited is not entered again (pointer equality first, `Expr.beqP`), so a path whose expressions
are exponential as trees is planned in the size of its graph.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
open Dreggference.Evm.SlabSolve (DivHint)
set_option autoImplicit false

/-! ## Planning: the atoms and entry reads of a path -/

structure Plan where
  base : List Expr := []
  loads : List Expr := []
  /-- The call data words read at a computed offset: base expression and literal offset. -/
  cds : List (Expr × Nat) := []
  /-- The words read from a segment's entry memory (`Mem.entry`), each at a multiple of 32: the
  snapshot, the address's base expression (none for base zero) and displacement. -/
  mems : List (Nat × Option Expr × Nat) := []
  deriving DecidableEq

/-- `l` with `x` appended unless it is there (pointer equality first). -/
def addP (l : List Expr) (x : Expr) : List Expr := if l.any (·.beqP x) then l else l ++ [x]

/-- `l` with the call data record `x` appended unless it is there. -/
def addCd (l : List (Expr × Nat)) (x : Expr × Nat) : List (Expr × Nat) :=
  if l.any (fun p => p.1.beqP x.1 && p.2 == x.2) then l else l ++ [x]

/-- `l` with the entry memory record `x` appended unless it is there. -/
def addMem (l : List (Nat × Option Expr × Nat)) (x : Nat × Option Expr × Nat) :
    List (Nat × Option Expr × Nat) :=
  if l.any (fun p => p.1 == x.1 && optBeqP p.2.1 x.2.1 && p.2.2 == x.2.2) then l else l ++ [x]

/-- A memory access's base: a literal as a displacement over base zero, any other word as the base
(`memBase`). -/
def baseForm (b : Expr) : Option Expr × Nat :=
  match b.litOf? with
  | some n => (none, n % W)
  | none => (some b, 0)

/-- The displacements of the aligned words that hold `l` bytes from displacement `c`. -/
def winDisps (c l : Nat) : List Nat :=
  (List.range ((c % 32 + l + 31) / 32)).map fun j => 32 * (c / 32) + 32 * j

/-- The offsets into a piece at byte `p` of a write's bytes, `l` long, that the write's window words
read from, for a write whose bytes start at byte `s` of its first window word: zero, and each
window word's start inside the piece. -/
def winOffs (s p l : Nat) : List Nat :=
  0 :: (List.range ((s + p + l) / 32 + 1)).filterMap fun k =>
    if s + p < 32 * k ∧ 32 * k < s + p + l then some (32 * k - s - p) else none

mutual
/-- Plan `e` with the observations `dfd` defined by guards: add its atoms and entry reads to
the plan, visiting each node once (`st.2` are the nodes visited). -/
def Expr.planS (dfd : List Nat) (e : Expr) (st : Plan × List Expr) : Plan × List Expr :=
  if st.2.any (·.beqP e) then st else
  match e with
  | .lit _ => (st.1, e :: st.2)
  | .env _ | .rdsize _ | .arg (.lit _) _ => ({ st.1 with base := addP st.1.base e }, e :: st.2)
  | .arg b o =>
    let st' := b.planS dfd (st.1, e :: st.2)
    ({ st'.1 with cds := addCd st'.1.cds (b, o) }, st'.2)
  | .obs i =>
    if i ∈ dfd then (st.1, e :: st.2) else ({ st.1 with base := addP st.1.base e }, e :: st.2)
  | .op1 _ a => a.planS dfd (st.1, e :: st.2)
  | .op2 _ a b => b.planS dfd (a.planS dfd (st.1, e :: st.2))
  | .op3 _ a b c => c.planS dfd (b.planS dfd (a.planS dfd (st.1, e :: st.2)))
  | .keccak d => d.planS dfd (st.1, e :: st.2)
  | .load h x => h.planLoad dfd x (x.planS dfd (st.1, e :: st.2))
  | .word d => match d with
    | .rd _ _ 32 .nil => ({ st.1 with base := addP st.1.base e }, e :: st.2)
    | _ => d.planS dfd (st.1, e :: st.2)
def Data.planS (dfd : List Nat) : Data → Plan × List Expr → Plan × List Expr
  | .nil, st => st
  | .cons x xs, st => xs.planS dfd (x.planS dfd st)
  | .part x _ _ xs, st => xs.planS dfd (x.planS dfd st)
  | .cd (.lit n) o l xs, st =>
    let b := (List.range ((l + 31) / 32)).foldl (fun b k => addP b (.arg (.lit n) (o + 32 * k))) st.1.base
    xs.planS dfd ({ st.1 with base := b }, st.2)
  | .cd b o l xs, st =>
    let st' := b.planS dfd st
    let c := (List.range ((l + 31) / 32)).foldl (fun c k => addCd c (b, o + 32 * k)) st'.1.cds
    xs.planS dfd ({ st'.1 with cds := c }, st'.2)
  | .rd j o l xs, st =>
    let b := (List.range ((l + 31) / 32)).foldl
      (fun b k => addP b (.word (.rd j (o + 32 * k) 32 .nil))) st.1.base
    xs.planS dfd ({ st.1 with base := b }, st.2)
  | .lit _ xs, st | .zeros _ xs, st => xs.planS dfd st
  | .mem h b c l xs, st =>
    let st' := match b.litOf? with | some _ => st | none => b.planS dfd st
    xs.planS dfd (h.planWords dfd (baseForm b).1 (winDisps ((baseForm b).2 + c) l) st')
/-- Plan what the lowering reads for a write of `d` over the window words of its memory: its
pieces' words at every offset a window word starts at (`winOffs`), `s` being the byte of the first
window word the write starts at and `p` the byte of the piece in `d`. -/
def Data.planWin (dfd : List Nat) (s : Nat) : Data → Nat → Plan × List Expr → Plan × List Expr
  | .nil, _, st => st
  | .cons x xs, p, st => xs.planWin dfd s (p + 32) (x.planS dfd st)
  | .part x _ l xs, p, st => xs.planWin dfd s (p + l) (x.planS dfd st)
  | .cd b o l xs, p, st =>
    match b.litOf? with
    | some n =>
      let bs := (winOffs s p l).foldl (fun bs a => addP bs (.arg (.lit n) (o + a))) st.1.base
      xs.planWin dfd s (p + l) ({ st.1 with base := bs }, st.2)
    | none =>
      let st' := b.planS dfd st
      let c := (winOffs s p l).foldl (fun c a => addCd c (b, o + a)) st'.1.cds
      xs.planWin dfd s (p + l) ({ st'.1 with cds := c }, st'.2)
  | .rd j o l xs, p, st =>
    let bs := (winOffs s p l).foldl (fun bs a => addP bs (.word (.rd j (o + a) 32 .nil))) st.1.base
    xs.planWin dfd s (p + l) ({ st.1 with base := bs }, st.2)
  | .lit bs xs, p, st => xs.planWin dfd s (p + bs.length) st
  | .zeros l xs, p, st => xs.planWin dfd s (p + l) st
  | .mem h b c l xs, p, st =>
    let st' := match b.litOf? with | some _ => st | none => b.planS dfd st
    xs.planWin dfd s (p + l) (h.planWords dfd (baseForm b).1 (winDisps ((baseForm b).2 + c) l) st')
/-- Plan the memory words at the displacements `ds` over the base `bo`: the entry records they
reach, and what each write over them reads. -/
def Mem.planWords (dfd : List Nat) (bo : Option Expr) (ds : List Nat) :
    Mem → Plan × List Expr → Plan × List Expr
  | .zero, st => st
  | .entry b, st => (ds.foldl (fun pl d => { pl with mems := addMem pl.mems (b, bo, d) }) st.1, st.2)
  | .write h c o d, st =>
    let st1 := match c.litOf? with | some _ => st | none => c.planS dfd st
    h.planWords dfd bo ds (d.planWin dfd (((baseForm c).2 + o) % 32) 0 st1)
def Store.planLoad (dfd : List Nat) : Store → Expr → Plan × List Expr → Plan × List Expr
  | .init, x, st => ({ st.1 with loads := addP st.1.loads x }, st.2)
  | .write h k v, x, st => h.planLoad dfd x (v.planS dfd (k.planS dfd st))
end

/-! ## Public chunks -/

/-- Expressions paired with consecutive chunks from `start`. -/
def mkIns (pub : List WWord) : Nat → List Expr → Inputs
  | _, [] => []
  | i, e :: es => (e, chunk pub i) :: mkIns pub (i + 1) es

theorem mem_mkIns {pub : List WWord} : ∀ {i : Nat} {es : List Expr} {e : Expr} {c : List SlabLin},
    (e, c) ∈ mkIns pub i es → ∃ j, j < es.length ∧ c = chunk pub (i + j) ∧ e ∈ es
  | _, [], _, _, h => by cases h
  | i, x :: es, e, c, h => by
    simp only [mkIns, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨0, by simp, by simp, List.mem_cons_self⟩
    · obtain ⟨j, hj, hc, he⟩ := mem_mkIns h
      exact ⟨j + 1, by simp; omega, by rw [hc]; congr 1; omega, List.mem_cons_of_mem _ he⟩

/-- Storage read entries: key expression, key chunk, value chunk. -/
def mkLoads (pub : List WWord) (ks vs : Nat) : List Expr → List (Expr × List SlabLin × List SlabLin)
  | [] => []
  | k :: rest => (k, chunk pub ks, chunk pub vs) :: mkLoads pub (ks + 1) (vs + 1) rest

/-- Entry memory record entries: snapshot and address form, address chunk, word chunk. -/
def mkMems (pub : List WWord) (ks vs : Nat) :
    List (Nat × Option Expr × Nat) → List ((Nat × Option Expr × Nat) × List SlabLin × List SlabLin)
  | [] => []
  | x :: rest => (x, chunk pub ks, chunk pub vs) :: mkMems pub (ks + 1) (vs + 1) rest

/-- Call data record entries: base and offset, base chunk, word chunk. -/
def mkCds (pub : List WWord) (ks vs : Nat) :
    List (Expr × Nat) → List ((Expr × Nat) × List SlabLin × List SlabLin)
  | [] => []
  | x :: rest => (x, chunk pub ks, chunk pub vs) :: mkCds pub (ks + 1) (vs + 1) rest

/-! ## Checks -/

/-- Lower each guard-defined observation's definition, through the memo, and add the
observation to the memo with its definition's limbs; returns the memo. -/
def defsPass (L : Loads) (m : Memo) : List (Nat × Expr) → SlabM Memo
  | [] => pure m
  | (i, e) :: rest => do
    let r ← compileE L m e
    defsPass L (r.2.add (.obs i) r.1 []) rest

/-- Check each expression against its chunk, through the memo; returns the memo. -/
def checkOuts (L : Loads) (m : Memo) : Inputs → SlabM Memo
  | [] => pure m
  | (e, c) :: rest => do
    let r ← compileE L m e
    assertLins r.1 c
    checkOuts L r.2 rest

/-- Check each word to be a multiple of 32 below `2^128` (`checkBaseW`, three rows), through the
memo; returns the memo. -/
def checkBases (L : Loads) (m : Memo) : List Expr → SlabM Memo
  | [] => pure m
  | c :: rest => do
    let r ← compileE L m c
    checkBaseW r.1
    checkBases L r.2 rest

/-- Check each branch condition's direction, through the memo; returns the memo. -/
def checkConds (L : Loads) (m : Memo) : List (Expr × Bool) → SlabM Memo
  | [] => pure m
  | (c, d) :: rest => do
    let r ← compileE L m c
    let f ← isZeroW r.1
    emitRow (SlabAndRow.eqLin f (SlabLin.const (if d then 0#64 else 1#64)))
    checkConds L r.2 rest

/-! ## The path circuit -/

structure PathSpec where
  plan : Plan
  /-- Observations named by guards, with their definitions, in the path's order. -/
  defs : List (Nat × Expr)
  /-- The conditions the circuit checks: branch directions and the other guards. -/
  conds : List (Expr × Bool)
  outs : List Expr
  /-- The record writes: the storage word after the path at each record key. -/
  fins : List Expr := []
  /-- Words the circuit checks to be multiples of 32 below `2^128` (a segment's memory write
  bases, `Seg.memBases`). -/
  bases : List Expr := []
  deriving DecidableEq

def PathSpec.size (P : PathSpec) : Nat :=
  4 * (P.plan.base.length + 2 * P.plan.loads.length + P.outs.length + P.fins.length +
    2 * P.plan.cds.length + 2 * P.plan.mems.length)

def PathSpec.nb (P : PathSpec) : Nat := P.plan.base.length
def PathSpec.nl (P : PathSpec) : Nat := P.plan.loads.length
/-- The first word of the record writes. -/
def PathSpec.nf (P : PathSpec) : Nat := P.nb + 2 * P.nl + P.outs.length
def PathSpec.nc (P : PathSpec) : Nat := P.plan.cds.length
/-- The first word of the call data record bases. -/
def PathSpec.ncb (P : PathSpec) : Nat := P.nf + P.fins.length
def PathSpec.nm (P : PathSpec) : Nat := P.plan.mems.length
/-- The first word of the entry memory record addresses. -/
def PathSpec.nmb (P : PathSpec) : Nat := P.ncb + 2 * P.nc

/-- The records the circuit reads against, at their public words `pub`. -/
def PathSpec.loadsOf (P : PathSpec) (pub : List WWord) : Loads :=
  { st := mkLoads pub P.nb (P.nb + P.nl) P.plan.loads, cd := mkCds pub P.ncb (P.ncb + P.nc) P.plan.cds,
    mem := mkMems pub P.nmb (P.nmb + P.nm) P.plan.mems }

/-- The path circuit's rows after its public words `pub`. One memo serves the whole path: the
definitions, the conditions, the outputs and the storage keys, so a subterm they share is
lowered once. -/
def pathBodyH (P : PathSpec) (pub : WVec P.size) : SlabM (WVec P.size × List DivHint) := do
  let L := P.loadsOf pub.words
  let m1 ← defsPass L { ins := mkIns pub.words 0 P.plan.base } P.defs
  let m2 ← checkConds L m1 P.conds
  let m2' ← checkBases L m2 P.bases
  let m3 ← checkOuts L m2' (mkIns pub.words (P.nb + 2 * P.nl) P.outs)
  let m4 ← checkOuts L m3 (L.st.map fun (k, kc, _) => (k, kc))
  let m5 ← checkOuts L m4 (mkIns pub.words P.nf P.fins)
  return (pub, m5.hints)

/-- The rows; `pathBodyH` also returns the division hints a prover needs for the witness. -/
def pathBody (P : PathSpec) (pub : WVec P.size) : SlabM (WVec P.size) := do
  let r ← pathBodyH P pub
  return r.1

def lowerPath (P : PathSpec) : SlabM (WVec P.size) := do
  let pub ← allocPubVec P.size
  pathBody P pub

/-- `lowerPath` with the division hints of its witness (`SlabSolve.solve`). -/
def lowerPathH (P : PathSpec) : SlabM (WVec P.size × List DivHint) := do
  let pub ← allocPubVec P.size
  pathBodyH P pub

/-- The two build the same circuit. -/
theorem lowerPathH_state (P : PathSpec) (s : SlabSt) :
    ((lowerPathH P).run s).2 = ((lowerPath P).run s).2 := by
  simp only [lowerPathH, lowerPath, pathBody, SlabM.run_bind, SlabM.run_pure]

theorem pathBody_run (P : PathSpec) (pub : WVec P.size) (s : SlabSt) :
    ((pathBody P pub).run s).1 = pub := by
  unfold pathBody pathBodyH
  simp only [SlabM.run_bind, SlabM.run_pure]

/-- The entry records a spec of one output plans, and whether its circuit lowers every operation. -/
def memProbe (e : Expr) : Nat × Bool :=
  let pl := (e.planS [] (({} : Plan), ([] : List Expr))).1
  let P : PathSpec := { plan := pl, defs := [], conds := [], outs := [e] }
  (pl.mems.length, lowered (SlabM.build (lowerPath P)))

/- A segment's word at a computed address of its entry memory is one record; through a write at
another computed address it is that record and the written word, selected on the addresses; 32
bytes at the literal 36 are two records, the words at 32 and 64. -/
#guard memProbe (.word (.mem (.entry 0) (.obs 0) 0 32 .nil)) == (1, true)
#guard memProbe (.word (.mem (.write (.entry 0) (.obs 1) 0 (.cons (.obs 2) .nil)) (.obs 0) 0 32 .nil)) == (1, true)
#guard memProbe (.word (.mem (.entry 0) (.lit 0) 36 32 .nil)) == (2, true)
#guard memProbe (.keccak (.mem (.write (.entry 0) (.obs 1) 4 (.part (.obs 2) 28 4 .nil)) (.obs 0) 0 64 .nil)) == (2, true)

/-! ## Soundness -/

theorem SlabSound.trivial (w : Nat → BitVec 64) {α : Type} (m : SlabM α) :
    SlabSound w m (fun _ => True) := ⟨fun _ _ => True.intro⟩

theorem SlabSound.and {w : Nat → BitVec 64} {α : Type} {m : SlabM α} {P Q : α → Prop}
    (h1 : SlabSound w m P) (h2 : SlabSound w m Q) : SlabSound w m (fun a => P a ∧ Q a) :=
  ⟨fun s hs => ⟨h1.hold s hs, h2.hold s hs⟩⟩

theorem SlabSound.forall_imp {w : Nat → BitVec 64} {α ι : Type} {m : SlabM α} {H : ι → Prop}
    {P : ι → α → Prop} (h : ∀ i, H i → SlabSound w m (P i)) :
    SlabSound w m (fun a => ∀ i, H i → P i a) :=
  ⟨fun s hs i hi => (h i hi).hold s hs⟩

/-- Each guard-defined observation is its definition's value in `env`. -/
def DefsHold (env : Env) (defs : List (Nat × Expr)) : Prop :=
  ∀ i e, (i, e) ∈ defs → env.obs i = e.eval env

theorem DefsHold.of_nil {env : Env} {defs : List (Nat × Expr)} (h : defs = []) :
    DefsHold env defs := fun _ _ hm => by rw [h] at hm; cases hm

theorem defsPass_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L) :
    ∀ (defs : List (Nat × Expr)) (m : Memo), MemoHold w env m → DefsHold env defs →
      SlabSound w (defsPass L m defs) (fun m' => MemoHold w env m')
  | [], _, hm, _ => SlabSound.pure w _ hm
  | (i, e) :: rest, m, hm, hd => by
    unfold defsPass
    apply (compileE_sound w env L hL m hm e).step; intro r hr
    have he : env.obs i = e.eval env := hd i e List.mem_cons_self
    refine defsPass_sound w env L hL rest _ (hr.memo.add [] ?_)
      (fun i' e' h => hd i' e' (List.mem_cons_of_mem _ h))
    show Holds w r.1 (env.obs i)
    rw [he]; exact hr.holds

theorem checkOuts_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L) :
    ∀ (m : Memo), MemoHold w env m → ∀ outs : Inputs, (∀ e c, (e, c) ∈ outs → c.length = 4) →
      SlabSound w (checkOuts L m outs) (fun m' =>
        (∀ e c, (e, c) ∈ outs → linsVal w c = (e.eval env).toNat) ∧
        MemoHold w env m' ∧ m.keys ⊆ m'.keys)
  | _, hm, [], _ => SlabSound.pure w _ ⟨fun _ _ h => (by cases h), hm, List.Subset.refl _⟩
  | m, hm, (e, c) :: rest, hs => by
    unfold checkOuts
    have hc := hs e c List.mem_cons_self
    apply (compileE_sound w env L hL m hm e).step; intro r hr
    apply (assertLins_sound w r.1 c (by rw [hr.holds.1, hc])).step; intro _ heq
    refine (checkOuts_sound w env L hL r.2 hr.memo rest
      (fun e' c' h => hs e' c' (List.mem_cons_of_mem _ h))).weaken fun m' ⟨hr', hm', hk'⟩ => ?_
    refine ⟨?_, hm', hr.keys.trans hk'⟩
    intro e' c' h
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [← heq, hr.holds.2]
    · exact hr' e' c' h

theorem checkBases_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L) :
    ∀ (m : Memo), MemoHold w env m → ∀ cs : List Expr,
      SlabSound w (checkBases L m cs) (fun m' =>
        (∀ c ∈ cs, (c.eval env).toNat % 32 = 0 ∧ (c.eval env).toNat < 2 ^ 128) ∧
        MemoHold w env m' ∧ m.keys ⊆ m'.keys)
  | _, hm, [] => SlabSound.pure w _ ⟨fun _ h => (by cases h), hm, List.Subset.refl _⟩
  | m, hm, c :: rest => by
    unfold checkBases
    apply (compileE_sound w env L hL m hm c).step; intro r hr
    apply (checkBaseW_sound w hr.holds).step; intro _ hb
    refine (checkBases_sound w env L hL r.2 hr.memo rest).weaken
      fun m' ⟨hr', hm', hk'⟩ => ⟨fun c' h => ?_, hm', hr.keys.trans hk'⟩
    rcases List.mem_cons.mp h with h | h
    · subst h; exact hb
    · exact hr' c' h

theorem checkConds_sound (w : Nat → BitVec 64) (env : Env) (L : Loads) (hL : LoadsHold w env L) :
    ∀ (m : Memo), MemoHold w env m → ∀ cs : List (Expr × Bool),
      SlabSound w (checkConds L m cs) (fun m' =>
        CondsHold env cs ∧ MemoHold w env m' ∧ m.keys ⊆ m'.keys)
  | _, hm, [] => SlabSound.pure w _ ⟨fun _ h => (by cases h), hm, List.Subset.refl _⟩
  | m, hm, (c, d) :: rest => by
    unfold checkConds
    apply (compileE_sound w env L hL m hm c).step; intro r hr
    apply (isZeroW_sound w r.1).step; intro f ⟨_, hfv⟩
    apply (emitRow_sound w _).step; intro _ hrow
    refine (checkConds_sound w env L hL r.2 hr.memo rest).weaken
      fun m' ⟨hr', hm', hk'⟩ => ⟨?_, hm', hr.keys.trans hk'⟩
    intro c' h
    rcases List.mem_cons.mp h with h | h
    · subst h
      rw [eqLin_sat_iff, eval_const] at hrow
      rw [hrow] at hfv
      have hv : linsVal w r.1 = (c.eval env).toNat := hr.holds.2
      show decide (c.eval env ≠ 0) = d
      by_cases h0 : c.eval env = 0
      · have h1 : linsVal w r.1 = 0 := by rw [hv, h0]; rfl
        rw [if_pos h1] at hfv
        cases d
        · simp [h0]
        · simp at hfv
      · have h1 : linsVal w r.1 ≠ 0 := by
          rw [hv]; intro h; exact h0 ((toNat_eq_zero_iff _).mp h)
        rw [if_neg h1] at hfv
        cases d
        · simp at hfv
        · simp [h0]
    · exact hr' c' h

/-! ## The path circuit's statement -/

theorem mkIns_fst (pub : List WWord) : ∀ (i : Nat) (es : List Expr), (mkIns pub i es).map Prod.fst = es
  | _, [] => rfl
  | i, e :: es => by simp [mkIns, mkIns_fst pub (i + 1) es]

theorem mem_mkLoads {pub : List WWord} : ∀ {ks vs : Nat} {ls : List Expr} {k : Expr}
    {kc vc : List SlabLin}, (k, kc, vc) ∈ mkLoads pub ks vs ls →
      ∃ j, j < ls.length ∧ kc = chunk pub (ks + j) ∧ vc = chunk pub (vs + j) ∧ k ∈ ls
  | _, _, [], _, _, _, h => by cases h
  | ks, vs, x :: ls, k, kc, vc, h => by
    simp only [mkLoads, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨0, by simp, by simp, by simp, List.mem_cons_self⟩
    · obtain ⟨j, hj, hk, hv, hm⟩ := mem_mkLoads h
      exact ⟨j + 1, by simp; omega, by rw [hk]; congr 1; omega, by rw [hv]; congr 1; omega,
        List.mem_cons_of_mem _ hm⟩

theorem mem_mkMems {pub : List WWord} : ∀ {ks vs : Nat} {ls : List (Nat × Option Expr × Nat)}
    {x : Nat × Option Expr × Nat} {kc vc : List SlabLin}, (x, kc, vc) ∈ mkMems pub ks vs ls →
      ∃ j, ls[j]? = some x ∧ kc = chunk pub (ks + j) ∧ vc = chunk pub (vs + j)
  | _, _, [], _, _, _, h => by cases h
  | ks, vs, y :: ls, x, kc, vc, h => by
    simp only [mkMems, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨0, rfl, by simp, by simp⟩
    · obtain ⟨j, hj, hk, hv⟩ := mem_mkMems h
      exact ⟨j + 1, hj, by rw [hk]; congr 1; omega, by rw [hv]; congr 1; omega⟩

theorem mem_mkCds {pub : List WWord} : ∀ {ks vs : Nat} {ls : List (Expr × Nat)} {x : Expr × Nat}
    {kc vc : List SlabLin}, (x, kc, vc) ∈ mkCds pub ks vs ls →
      ∃ j, ls[j]? = some x ∧ kc = chunk pub (ks + j) ∧ vc = chunk pub (vs + j)
  | _, _, [], _, _, _, h => by cases h
  | ks, vs, y :: ls, x, kc, vc, h => by
    simp only [mkCds, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨0, rfl, by simp, by simp⟩
    · obtain ⟨j, hj, hk, hv⟩ := mem_mkCds h
      exact ⟨j + 1, hj, by rw [hk]; congr 1; omega, by rw [hv]; congr 1; omega⟩

/-- What the published words claim about an environment: the atoms are the published atom
words, storage holds each published read word at its published key, and each guard-defined
observation is its definition's value. -/
structure PathHyp (w : Nat → BitVec 64) (env : Env) (P : PathSpec) (pub : List WWord) : Prop where
  atoms : InputsHold w env (mkIns pub 0 P.plan.base)
  reads : ∀ k kc vc, (k, kc, vc) ∈ mkLoads pub P.nb (P.nb + P.nl) P.plan.loads →
    (env.store (Nat.toU256 (linsVal w kc))).toNat = linsVal w vc
  defs : DefsHold env P.defs
  /-- Each published call data word is the call's 32 bytes from its published base plus its
  offset. -/
  cds : ∀ b o kc vc, ((b, o), kc, vc) ∈ mkCds pub P.ncb (P.ncb + P.nc) P.plan.cds →
    (Bytes.toU256 (env.ctx.calldata.sliceD (linsVal w kc + o) 32 0)).toNat = linsVal w vc
  /-- Each published entry memory word at a multiple of 32 is the snapshot's 32 bytes from its
  published address (the circuit reads records only at such addresses). -/
  mems : ∀ x kc vc, (x, kc, vc) ∈ mkMems pub P.nmb (P.nmb + P.nm) P.plan.mems →
    linsVal w kc % 32 = 0 → linsVal w vc = (memWord env (.entry x.1) (linsVal w kc)).toNat

/-- What the circuit then guarantees: the path's checked conditions hold, each published key is
the key the path reads, and each published output is the path's value. -/
structure PathConcl (w : Nat → BitVec 64) (env : Env) (P : PathSpec) (pub : List WWord) : Prop where
  conds : CondsHold env P.conds
  keys : ∀ k kc vc, (k, kc, vc) ∈ mkLoads pub P.nb (P.nb + P.nl) P.plan.loads →
    linsVal w kc = (k.eval env).toNat
  outs : ∀ e c, (e, c) ∈ mkIns pub (P.nb + 2 * P.nl) P.outs → linsVal w c = (e.eval env).toNat
  fins : ∀ e c, (e, c) ∈ mkIns pub P.nf P.fins → linsVal w c = (e.eval env).toNat
  /-- The checked words are multiples of 32 below `2^128`. -/
  bases : ∀ c ∈ P.bases, (c.eval env).toNat % 32 = 0 ∧ (c.eval env).toNat < 2 ^ 128

theorem lowerPath_bodyH_sound (w : Nat → BitVec 64) (P : PathSpec)
    (pub : WVec P.size) (env : Env) (hyp : PathHyp w env P pub.words) :
    SlabSound w (pathBodyH P pub) (fun _ => PathConcl w env P pub.words) := by
  have hlen : pub.words.length = P.size := pub.len_eq
  have hsize : P.size = 4 * (P.nb + 2 * P.nl + P.outs.length + P.fins.length + 2 * P.nc + 2 * P.nm) := rfl
  have hnf : P.nf = P.nb + 2 * P.nl + P.outs.length := rfl
  have hncb : P.ncb = P.nf + P.fins.length := rfl
  have hnmb : P.nmb = P.ncb + 2 * P.nc := rfl
  have hnl : P.nl = P.plan.loads.length := rfl
  have hL : LoadsHold w env (P.loadsOf pub.words) := by
    refine ⟨fun k kc vc hm => ?_, fun b o kc vc hm => ?_, fun b be d kc vc hm => ?_⟩
    · obtain ⟨j, hj, hkc, hvc, _⟩ := mem_mkLoads hm
      refine ⟨by rw [hkc]; apply chunk_length; rw [hlen, hsize]; omega,
        by rw [hvc]; apply chunk_length; rw [hlen, hsize]; omega, hyp.reads k kc vc hm⟩
    · obtain ⟨j, hj, hkc, hvc⟩ := mem_mkCds hm
      have hjl : j < P.nc := (List.getElem?_eq_some_iff.mp hj).1
      refine ⟨by rw [hkc]; apply chunk_length; rw [hlen, hsize]; omega,
        by rw [hvc]; apply chunk_length; rw [hlen, hsize]; omega, hyp.cds b o kc vc hm⟩
    · obtain ⟨j, hj, hkc, hvc⟩ := mem_mkMems hm
      have hjl : j < P.nm := (List.getElem?_eq_some_iff.mp hj).1
      refine ⟨by rw [hkc]; apply chunk_length; rw [hlen, hsize]; omega,
        by rw [hvc]; apply chunk_length; rw [hlen, hsize]; omega, hyp.mems (b, be, d) kc vc hm⟩
  unfold pathBodyH
  apply (defsPass_sound w env _ hL P.defs { ins := mkIns pub.words 0 P.plan.base } hyp.atoms
    hyp.defs).step; intro m1 hm1
  apply (checkConds_sound w env _ hL m1 hm1 P.conds).step; intro m2' ⟨hconds, hm2', _⟩
  apply (checkBases_sound w env _ hL m2' hm2' P.bases).step; intro m2 ⟨hbases, hm2, _⟩
  apply (checkOuts_sound w env _ hL m2 hm2 _ ?_).step
  · intro m3 ⟨houts, hm3, _⟩
    apply (checkOuts_sound w env _ hL m3 hm3 _ ?_).step
    · intro m4 ⟨hkeys, hm4, _⟩
      apply (checkOuts_sound w env _ hL m4 hm4 _ ?_).step
      · intro _ ⟨hfins, _, _⟩
        refine SlabSound.pure w _ ⟨hconds, fun k kc vc hm => ?_, houts, hfins, hbases⟩
        exact hkeys k kc (List.mem_map.mpr ⟨(k, kc, vc), hm, rfl⟩)
      · intro e c hm
        obtain ⟨j, hj, hcj, _⟩ := mem_mkIns hm
        rw [hcj]; apply chunk_length; rw [hlen, hsize]; omega
    · intro e c hm
      simp only [List.mem_map, Prod.mk.injEq] at hm
      obtain ⟨⟨k, kc, vc⟩, hmem, rfl, rfl⟩ := hm
      exact (hL.st k kc vc hmem).1
  · intro e c hm
    obtain ⟨j, hj, hcj, _⟩ := mem_mkIns hm
    rw [hcj]; apply chunk_length; rw [hlen, hsize]; omega

theorem lowerPath_body_sound (w : Nat → BitVec 64) (P : PathSpec)
    (pub : WVec P.size) (env : Env) (hyp : PathHyp w env P pub.words) :
    SlabSound w (pathBody P pub) (fun _ => PathConcl w env P pub.words) :=
  (lowerPath_bodyH_sound w P pub env hyp).step fun _ h => SlabSound.pure w _ h

/-! ## Public words -/

theorem defsPass_noPub (L : Loads) : ∀ (m : Memo) (defs : List (Nat × Expr)),
    NoPub (defsPass L m defs)
  | _, [] => NoPub.pure _
  | m, (i, e) :: rest => by
    unfold defsPass
    exact NoPub.bind (compileE_noPub L m e) fun _ => defsPass_noPub L _ rest

theorem checkOuts_noPub (L : Loads) : ∀ (m : Memo) (outs : Inputs), NoPub (checkOuts L m outs)
  | _, [] => NoPub.pure _
  | m, (e, c) :: rest => by
    unfold checkOuts
    exact NoPub.bind (compileE_noPub L m e) fun r =>
      NoPub.bind (NoPub.of (assertLins_pubIoRev _ _)) fun _ => checkOuts_noPub L r.2 rest

theorem checkBases_noPub (L : Loads) : ∀ (m : Memo) (cs : List Expr), NoPub (checkBases L m cs)
  | _, [] => NoPub.pure _
  | m, c :: rest => by
    unfold checkBases
    exact NoPub.bind (compileE_noPub L m c) fun r =>
      NoPub.bind (NoPub.of (checkBaseW_pubIoRev _)) fun _ => checkBases_noPub L r.2 rest

theorem checkConds_noPub (L : Loads) : ∀ (m : Memo) (cs : List (Expr × Bool)),
    NoPub (checkConds L m cs)
  | _, [] => NoPub.pure _
  | m, (c, d) :: rest => by
    unfold checkConds
    exact NoPub.bind (compileE_noPub L m c) fun r =>
      NoPub.bind (NoPub.of (isZeroW_pubIoRev _)) fun _ =>
      NoPub.bind (NoPub.of (emitRow_pubIoRev _)) fun _ => checkConds_noPub L r.2 rest

theorem pathBody_noPub (P : PathSpec) (pub : WVec P.size) : NoPub (pathBody P pub) :=
  NoPub.bind (NoPub.bind (defsPass_noPub _ _ _) fun _ => NoPub.bind (checkConds_noPub _ _ _) fun _ =>
    NoPub.bind (checkBases_noPub _ _ _) fun _ => NoPub.bind (checkOuts_noPub _ _ _) fun _ => NoPub.bind (checkOuts_noPub _ _ _) fun _ =>
      NoPub.bind (checkOuts_noPub _ _ _) fun _ => NoPub.pure _) fun _ => NoPub.pure _

/-- **The path circuit's statement.** Every witness satisfying the circuit publishes words
`pub` such that, for every environment whose atoms and entry storage agree with the published
words and whose guard-defined observations are their definitions' values, the path's checked
conditions hold, the published keys are the keys the path reads, the published outputs are
the path's writes and returned words, and the published record writes are the path's words
after its writes. -/
theorem lowerPath_sound (w : Nat → BitVec 64) (P : PathSpec) :
    SlabSoundPub w (lowerPath P) (fun pub => pub.vals w)
      (fun pub => ∀ env, PathHyp w env P pub.words → PathConcl w env P pub.words) := by
  unfold lowerPath
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w P.size) (fun pub s => pathBody_noPub P pub s)
    (fun pub s => by rw [pathBody_run]) ?_
  intro pub _
  refine (SlabSound.and (⟨fun s _ => pathBody_run P pub s⟩ : SlabSound w _ (fun r => r = pub))
    (SlabSound.forall_imp fun env hyp => lowerPath_body_sound w P pub env hyp)).weaken ?_
  rintro r ⟨rfl, h⟩
  exact h

end Dreggference.Evm.Sym
