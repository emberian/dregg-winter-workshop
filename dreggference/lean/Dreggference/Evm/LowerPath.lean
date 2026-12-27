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
* memory record addresses, `nm`: for each word the path reads of a segment's entry memory, or of it
  after some of the path's writes (`plan.mems`), its address, a multiple of 32 (`PathSpec.nmb`);
* memory record words, `nm`: that memory's 32 bytes from that address;
* range requests, `nr` (`plan.reqs`): for each `Expr.keccakR h x l`, its offset word, then (`nr`
  words on) its length word, then (`2 nr` on) its answer, Keccak-256 of the memory `h`'s bytes over
  that offset and length. The circuit checks the offset and length words against the expressions
  and uses the answer as the expression's value; the receiver discharges the answer outside the
  circuit (`ReqsHold`: the frame's table shows the range's words, a Keccak sponge hashes them).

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
  /-- The memory words read as records of the frame's read/write table, each at a multiple of 32:
  the memory read (a segment's entry memory, or that memory after some of its writes), the
  address's base expression (none for base zero) and displacement. -/
  mems : List (Mem × Option Expr × Nat) := []
  /-- The range requests: Keccak-256 of the memory over an offset and a length expression
  (`Expr.keccakR`), each published as its offset, length and answer words. -/
  reqs : List (Mem × Expr × Expr) := []
  deriving DecidableEq

/-- `l` with `x` appended unless it is there (pointer equality first). -/
def addP (l : List Expr) (x : Expr) : List Expr := if l.any (·.beqP x) then l else l ++ [x]

/-- `l` with the call data record `x` appended unless it is there. -/
def addCd (l : List (Expr × Nat)) (x : Expr × Nat) : List (Expr × Nat) :=
  if l.any (fun p => p.1.beqP x.1 && p.2 == x.2) then l else l ++ [x]

/-- `l` with the memory record `x` appended unless it is there. -/
def addMem (l : List (Mem × Option Expr × Nat)) (x : Mem × Option Expr × Nat) :
    List (Mem × Option Expr × Nat) :=
  if l.any (fun p => p.1.beqP x.1 && optBeqP p.2.1 x.2.1 && p.2.2 == x.2.2) then l else l ++ [x]

/-- `l` with the request `x` appended unless it is there. -/
def addReq (l : List (Mem × Expr × Expr)) (x : Mem × Expr × Expr) : List (Mem × Expr × Expr) :=
  if l.any (fun p => p.1.beqP x.1 && p.2.1.beqP x.2.1 && p.2.2.beqP x.2.2) then l else l ++ [x]

/-- The displacements of the aligned words that hold `l` bytes from displacement `c`. -/
def winDisps (c l : Nat) : List Nat :=
  (List.range ((c % 32 + l + 31) / 32)).map fun j => 32 * (c / 32) + 32 * j

/-- Whether two word forms are equal, decided from their form alone where it can be (`MAddr.same?`):
both of base zero, or of the same base expression, compare their displacements. -/
def formSame? (bo : Option Expr) (D : Nat) (wb : Option Expr) (W : Nat) : Option Bool :=
  match bo, wb with
  | none, none => some (D == W)
  | some x, some y => if x.beqP y then some (D == W) else none
  | _, _ => none

/-- Whether the word of form `(bo, D)` is undecided against a window word of the write of `d` at
`c + o`: its form neither equals nor differs from one of them (the lowering would select on it). -/
def undecided (sp : MemShape) (bo : Option Expr) (D : Nat) (c : Expr) (o : Nat) (d : Data) : Bool :=
  (List.range (winCount (((baseSplit sp c).2 + o) % 32) d.size)).any fun k =>
    (formSame? bo D (baseSplit sp c).1 (32 * (((baseSplit sp c).2 + o) / 32) + 32 * k)).isNone

/-- The offsets into a piece at byte `p` of a write's bytes, `l` long, that the write's window words
read from, for a write whose bytes start at byte `s` of its first window word: zero, and each
window word's start inside the piece. -/
def winOffs (s p l : Nat) : List Nat :=
  0 :: (List.range ((s + p + l) / 32 + 1)).filterMap fun k =>
    if s + p < 32 * k ∧ 32 * k < s + p + l then some (32 * k - s - p) else none

mutual
/-- Plan `e` with the observations `dfd` defined by guards: add its atoms and entry reads to
the plan, visiting each node once (`st.2` are the nodes visited). -/
def Expr.planS (sp : MemShape) (dfd : List Nat) (rec : Bool) (e : Expr) (st : Plan × List Expr) : Plan × List Expr :=
  if st.2.any (·.beqP e) then st else
  match e with
  | .lit _ => (st.1, e :: st.2)
  | .env _ | .rdsize _ | .arg (.lit _) _ => ({ st.1 with base := addP st.1.base e }, e :: st.2)
  | .arg b o =>
    let st' := b.planS sp dfd rec (st.1, e :: st.2)
    ({ st'.1 with cds := addCd st'.1.cds (b, o) }, st'.2)
  | .obs i =>
    if i ∈ dfd then (st.1, e :: st.2) else ({ st.1 with base := addP st.1.base e }, e :: st.2)
  | .op1 _ a => a.planS sp dfd rec (st.1, e :: st.2)
  | .op2 _ a b => b.planS sp dfd rec (a.planS sp dfd rec (st.1, e :: st.2))
  | .op3 _ a b c => c.planS sp dfd rec (b.planS sp dfd rec (a.planS sp dfd rec (st.1, e :: st.2)))
  | .keccak d => d.planS sp dfd rec (st.1, e :: st.2)
  | .load h x => h.planLoad sp dfd rec x (x.planS sp dfd rec (st.1, e :: st.2))
  | .word d => match d with
    | .rd _ _ 32 .nil => ({ st.1 with base := addP st.1.base e }, e :: st.2)
    | d => d.planS sp dfd rec (st.1, e :: st.2)
  | .keccakR h x l =>
    let st' := l.planS sp dfd rec (x.planS sp dfd rec (st.1, e :: st.2))
    ({ st'.1 with reqs := addReq st'.1.reqs (h, x, l) }, st'.2)
def Data.planS (sp : MemShape) (dfd : List Nat) (rec : Bool) : Data → Plan × List Expr → Plan × List Expr
  | .nil, st => st
  | .cons x xs, st => xs.planS sp dfd rec (x.planS sp dfd rec st)
  | .part x _ _ xs, st => xs.planS sp dfd rec (x.planS sp dfd rec st)
  | .cd (.lit n) o l xs, st =>
    let b := (List.range ((l + 31) / 32)).foldl (fun b k => addP b (.arg (.lit n) (o + 32 * k))) st.1.base
    xs.planS sp dfd rec ({ st.1 with base := b }, st.2)
  | .cd b o l xs, st =>
    let st' := b.planS sp dfd rec st
    let c := (List.range ((l + 31) / 32)).foldl (fun c k => addCd c (b, o + 32 * k)) st'.1.cds
    xs.planS sp dfd rec ({ st'.1 with cds := c }, st'.2)
  | .rd j o l xs, st =>
    let b := (List.range ((l + 31) / 32)).foldl
      (fun b k => addP b (.word (.rd j (o + 32 * k) 32 .nil))) st.1.base
    xs.planS sp dfd rec ({ st.1 with base := b }, st.2)
  | .lit _ xs, st | .zeros _ xs, st => xs.planS sp dfd rec st
  | .mem h b c l xs, st =>
    let st' := match b.litOf? with | some _ => st | none => b.planS sp dfd rec st
    xs.planS sp dfd rec (h.planWords sp dfd rec (baseSplit sp b).1 (winDisps ((baseSplit sp b).2 + c) l) st')
/-- Plan what the lowering reads for a write of `d` over the window words of its memory: its
pieces' words at every offset a window word starts at (`winOffs`), `s` being the byte of the first
window word the write starts at and `p` the byte of the piece in `d`. -/
def Data.planWin (sp : MemShape) (dfd : List Nat) (rec : Bool) (s : Nat) : Data → Nat → Plan × List Expr → Plan × List Expr
  | .nil, _, st => st
  | .cons x xs, p, st => xs.planWin sp dfd rec s (p + 32) (x.planS sp dfd rec st)
  | .part x _ l xs, p, st => xs.planWin sp dfd rec s (p + l) (x.planS sp dfd rec st)
  | .cd b o l xs, p, st =>
    match b.litOf? with
    | some n =>
      let bs := (winOffs s p l).foldl (fun bs a => addP bs (.arg (.lit n) (o + a))) st.1.base
      xs.planWin sp dfd rec s (p + l) ({ st.1 with base := bs }, st.2)
    | none =>
      let st' := b.planS sp dfd rec st
      let c := (winOffs s p l).foldl (fun c a => addCd c (b, o + a)) st'.1.cds
      xs.planWin sp dfd rec s (p + l) ({ st'.1 with cds := c }, st'.2)
  | .rd j o l xs, p, st =>
    let bs := (winOffs s p l).foldl (fun bs a => addP bs (.word (.rd j (o + a) 32 .nil))) st.1.base
    xs.planWin sp dfd rec s (p + l) ({ st.1 with base := bs }, st.2)
  | .lit bs xs, p, st => xs.planWin sp dfd rec s (p + bs.length) st
  | .zeros l xs, p, st => xs.planWin sp dfd rec s (p + l) st
  | .mem h b c l xs, p, st =>
    let st' := match b.litOf? with | some _ => st | none => b.planS sp dfd rec st
    xs.planWin sp dfd rec s (p + l) (h.planWords sp dfd rec (baseSplit sp b).1 (winDisps ((baseSplit sp b).2 + c) l) st')
/-- Plan the memory words at the displacements `ds` over the base `bo`: the entry records they
reach (a memory a copy of a length that is not a literal wrote, `Mem.copy`, is read through
records too: the frame's table holds the copy's words), and what each write over them reads, as `memWordW` reads them: with `rec`, a word whose form
is undecided against a window word of a write is a record of the memory up to that write (a read of
the table at that time); else a write decided to miss the word is passed over, one decided to fill
it gives it from its data alone (`winHit`), and any other is read through. -/
def Mem.planWords (sp : MemShape) (dfd : List Nat) (rec : Bool) (bo : Option Expr) (ds : List Nat) :
    Mem → Plan × List Expr → Plan × List Expr
  | .zero, st => st
  | .entry b, st => (ds.foldl (fun pl d => { pl with mems := addMem pl.mems (.entry b, bo, d) }) st.1, st.2)
  | .copy h c s o l, st =>
    (ds.foldl (fun pl d => { pl with mems := addMem pl.mems (.copy h c s o l, bo, d) }) st.1, st.2)
  | .write h c o d, st =>
    let here := if rec then ds.filter (fun D => undecided sp bo D c o d) else []
    let rest := if rec then ds.filter (fun D => !undecided sp bo D c o d) else ds
    let hit := fun D => winHit sp ⟨bo.map (·, []), D⟩ c o d
    let down := rest.filter fun D => match hit D with | .cover _ => false | _ => true
    let opn := rest.any fun D => match hit D with | .open => true | _ => false
    let dat := rest.any fun D => match hit D with | .miss => false | _ => true
    let st0 := (here.foldl (fun pl D => { pl with mems := addMem pl.mems (.write h c o d, bo, D) }) st.1, st.2)
    let st1 := if opn then (match c.litOf? with | some _ => st0 | none => c.planS sp dfd rec st0) else st0
    let st2 := if dat then d.planWin sp dfd rec (((baseSplit sp c).2 + o) % 32) 0 st1 else st1
    match down with
    | [] => st2
    | _ :: _ => h.planWords sp dfd rec bo down st2
def Store.planLoad (sp : MemShape) (dfd : List Nat) (rec : Bool) : Store → Expr → Plan × List Expr → Plan × List Expr
  | .init, x, st => ({ st.1 with loads := addP st.1.loads x }, st.2)
  | .write h k v, x, st => h.planLoad sp dfd rec x (v.planS sp dfd rec (k.planS sp dfd rec st))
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

/-- Memory record entries: the memory read and address form, address chunk, word chunk. -/
def mkMems (pub : List WWord) (ks vs : Nat) :
    List (Mem × Option Expr × Nat) → List ((Mem × Option Expr × Nat) × List SlabLin × List SlabLin)
  | [] => []
  | x :: rest => (x, chunk pub ks, chunk pub vs) :: mkMems pub (ks + 1) (vs + 1) rest

/-- Range request entries: the request, offset chunk, length chunk, answer chunk. -/
def mkReqs (pub : List WWord) (os ls as : Nat) :
    List (Mem × Expr × Expr) → List ((Mem × Expr × Expr) × List SlabLin × List SlabLin × List SlabLin)
  | [] => []
  | x :: rest => (x, chunk pub os, chunk pub ls, chunk pub as) :: mkReqs pub (os + 1) (ls + 1) (as + 1) rest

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

/-- Check each word to be below `2^128` with its low five bits its offset in the shape
(`checkBaseW`, three rows), through the memo; returns the memo. -/
def checkBases (L : Loads) (m : Memo) : List Expr → SlabM Memo
  | [] => pure m
  | c :: rest => do
    let r ← compileE L m c
    checkBaseW r.1 (L.shape.off c)
    checkBases L r.2 rest

/-- Check each branch direction. The ordinary ISZERO lowering flips just the low bit
of a known flag and tests all four limbs of an arbitrary word. -/
def checkConds (L : Loads) (m : Memo) : List (Expr × Bool) → SlabM Memo
  | [] => pure m
  | (c, d) :: rest => do
    let r ← compileE L m c
    let z ← op1L .iszero c r.1
    emitRow (SlabAndRow.eqLin (z.headD SlabLin.zero) (SlabLin.const (if d then 0#64 else 1#64)))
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
  /-- The stage of each output (`ostg[j]?`; none: the last pass). An output of stage `s` is checked
  in the pass that reads only the memory records of memories at most `s` writes over their root
  (`Loads.upTo`), so it is right whenever those records are (`StagedConcl`). -/
  ostg : List (Option Nat) := []
  /-- The stage of each checked base, as `ostg` (every base listed is staged). -/
  bstg : List Nat := []
  /-- The template's shape (`MemShape`): the offset of each computed base in its aligned word is
  decided from it (`MemShape.off`), and the circuit checks each base's low five bits against it. -/
  shape : MemShape := []
  deriving DecidableEq

/-- The elements of `l` whose index from `i` satisfies `p`. -/
def selAt {α : Type} (p : Nat → Bool) : Nat → List α → List α
  | _, [] => []
  | i, x :: xs => if p i then x :: selAt p (i + 1) xs else selAt p (i + 1) xs

theorem mem_selAt {α : Type} {p : Nat → Bool} : ∀ {i : Nat} {l : List α} {x : α}, x ∈ selAt p i l → x ∈ l
  | _, [], _, h => by cases h
  | i, y :: l, x, h => by
    unfold selAt at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_selAt h)
    · exact List.mem_cons_of_mem _ (mem_selAt h)

theorem get_mem_selAt {α : Type} {p : Nat → Bool} : ∀ {i j : Nat} {l : List α} {x : α},
    l[j]? = some x → p (i + j) = true → x ∈ selAt p i l
  | _, _, [], _, h, _ => by cases h
  | i, 0, y :: l, x, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    unfold selAt; rw [if_pos (by simpa using hp)]; exact List.mem_cons_self
  | i, j + 1, y :: l, x, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    have := get_mem_selAt (i := i + 1) h (by rw [show i + 1 + j = i + (j + 1) by omega]; exact hp)
    unfold selAt; split
    · exact List.mem_cons_of_mem _ this
    · exact this

/-- The number of staged passes: one more than every stage. -/
def PathSpec.nstg (P : PathSpec) : Nat := (P.ostg.filterMap id ++ P.bstg).foldl max 0 + 1

theorem lt_foldl_max : ∀ (l : List Nat) (a x : Nat), x ∈ l ∨ x ≤ a → x < l.foldl max a + 1
  | [], a, x, h => by
    rcases h with h | h
    · cases h
    · simp only [List.foldl_nil]; omega
  | y :: l, a, x, h => by
    simp only [List.foldl_cons]
    refine lt_foldl_max l (max a y) x ?_
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr (Nat.le_max_right _ _)
      · exact .inl h
    · exact .inr (Nat.le_trans h (Nat.le_max_left _ _))

theorem PathSpec.ostg_lt (P : PathSpec) {j s : Nat} (h : P.ostg[j]?.join = some s) : s < P.nstg := by
  refine lt_foldl_max _ 0 s (.inl (List.mem_append_left _ (List.mem_filterMap.2 ⟨some s, ?_, rfl⟩)))
  cases hj : P.ostg[j]? with
  | none => rw [hj] at h; cases h
  | some x => rw [hj] at h; simp only [Option.join_some] at h; subst h; exact List.mem_of_getElem? hj

theorem PathSpec.bstg_lt (P : PathSpec) {j s : Nat} (h : P.bstg[j]? = some s) : s < P.nstg :=
  lt_foldl_max _ 0 s (.inl (List.mem_append_right _ (List.mem_of_getElem? h)))

def PathSpec.size (P : PathSpec) : Nat :=
  4 * (P.plan.base.length + 2 * P.plan.loads.length + P.outs.length + P.fins.length +
    2 * P.plan.cds.length + 2 * P.plan.mems.length + 3 * P.plan.reqs.length)

def PathSpec.nb (P : PathSpec) : Nat := P.plan.base.length
def PathSpec.nl (P : PathSpec) : Nat := P.plan.loads.length
/-- The first word of the record writes. -/
def PathSpec.nf (P : PathSpec) : Nat := P.nb + 2 * P.nl + P.outs.length
def PathSpec.nc (P : PathSpec) : Nat := P.plan.cds.length
/-- The first word of the call data record bases. -/
def PathSpec.ncb (P : PathSpec) : Nat := P.nf + P.fins.length
def PathSpec.nm (P : PathSpec) : Nat := P.plan.mems.length
/-- The first word of the memory record addresses. -/
def PathSpec.nmb (P : PathSpec) : Nat := P.ncb + 2 * P.nc
def PathSpec.nr (P : PathSpec) : Nat := P.plan.reqs.length
/-- The first word of the request offsets; the lengths follow at `nrb + nr`, the answers at
`nrb + 2 nr`. -/
def PathSpec.nrb (P : PathSpec) : Nat := P.nmb + 2 * P.nm

/-- The records the circuit reads against, at their public words `pub`. -/
def PathSpec.loadsOf (P : PathSpec) (pub : List WWord) : Loads :=
  { st := mkLoads pub P.nb (P.nb + P.nl) P.plan.loads, cd := mkCds pub P.ncb (P.ncb + P.nc) P.plan.cds,
    mem := mkMems pub P.nmb (P.nmb + P.nm) P.plan.mems,
    req := mkReqs pub P.nrb (P.nrb + P.nr) (P.nrb + 2 * P.nr) P.plan.reqs, shape := P.shape }

/-- The bases and outputs of stage `s`, through the memo, reading only the memory records of
memories at most `s` writes over their root; then the later stages. -/
def stagePass (P : PathSpec) (pub : List WWord) : Memo → List Nat → SlabM Memo
  | m, [] => pure m
  | m, s :: ss => do
    let L := (P.loadsOf pub).upTo s
    let m1 ← checkBases L m (selAt (fun j => P.bstg[j]? == some s) 0 P.bases)
    let m2 ← checkOuts L m1 (selAt (fun j => P.ostg[j]?.join == some s) 0 (mkIns pub (P.nb + 2 * P.nl) P.outs))
    stagePass P pub m2 ss

/-- The path circuit's rows after its public words `pub`. One memo serves the whole path: the
definitions (reading the records of entry memories only), the staged bases and outputs in stage
order (`stagePass`), then the conditions, the other bases and outputs and the storage keys, so a
subterm they share is lowered once. -/
def pathBodyH (P : PathSpec) (pub : WVec P.size) : SlabM (WVec P.size × List DivHint) := do
  let L := P.loadsOf pub.words
  let m0 ← defsPass (L.upTo 0) { ins := mkIns pub.words 0 P.plan.base } P.defs
  let m1 ← stagePass P pub.words m0 (List.range P.nstg)
  let m2 ← checkConds L m1 P.conds
  let m2' ← checkBases L m2 (selAt (fun j => P.bstg[j]? == none) 0 P.bases)
  let m3 ← checkOuts L m2' (selAt (fun j => P.ostg[j]?.join == none) 0 (mkIns pub.words (P.nb + 2 * P.nl) P.outs))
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
  let pl := (e.planS [] [] true (({} : Plan), ([] : List Expr))).1
  let P : PathSpec := { plan := pl, defs := [], conds := [], outs := [e] }
  (pl.mems.length, lowered (SlabM.build (lowerPath P)))

/- A segment's word at a computed address of its entry memory is one record; through a write at
another computed address it is one record of the memory after the write (the table resolves the
addresses); 32 bytes at the literal 36 are two records, the words at 32 and 64. -/
#guard memProbe (.word (.mem (.entry 0) (.obs 0) 0 32 .nil)) == (1, true)
#guard memProbe (.word (.mem (.write (.entry 0) (.obs 1) 0 (.cons (.obs 2) .nil)) (.obs 0) 0 32 .nil)) == (1, true)
#guard memProbe (.word (.mem (.entry 0) (.lit 0) 36 32 .nil)) == (2, true)
#guard memProbe (.keccak (.mem (.write (.entry 0) (.obs 1) 4 (.part (.obs 2) 28 4 .nil)) (.obs 0) 0 64 .nil)) == (2, true)

/-- `memProbe` for a template of shape `sp`. -/
def memProbeS (sp : MemShape) (e : Expr) : Nat × Bool :=
  let pl := (e.planS sp [] true (({} : Plan), ([] : List Expr))).1
  let P : PathSpec := { plan := pl, defs := [], conds := [], outs := [e], shape := sp }
  (pl.mems.length, lowered (SlabM.build (lowerPath P)))

/- With the base `obs 0` at offset 4 in its word, its 32 bytes are two records of the aligned words
they overlap; at offset 0 one; a 32-byte write at that base is merged into both words it overlaps,
read beneath it as the two entry records. The offset of a base computed from a named word is decided
from its form: `and(add(x, 31), not(31))` is aligned whatever `x` is, `x + 36` has `x`'s offset plus 4. -/
#guard memProbeS [(.obs 0, 4)] (.word (.mem (.entry 0) (.obs 0) 0 32 .nil)) == (2, true)
#guard memProbeS [(.obs 0, 0)] (.word (.mem (.entry 0) (.obs 0) 0 32 .nil)) == (1, true)
#guard memProbeS [(.obs 0, 4)] (.word (.mem (.write (.entry 0) (.obs 0) 0 (.cons (.obs 2) .nil)) (.obs 0) 0 32 .nil)) == (2, true)
#guard lowFive [] (.op2 .and (.op2 .add (.obs 0) (.lit 31)) (.lit (2 ^ 256 - 32))) == some 0
#guard lowFive [(.obs 0, 4)] (.op2 .add (.obs 0) (.lit 36)) == some 8
#guard lowFive [] (.op2 .add (.obs 0) (.lit 36)) == none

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
        (∀ c ∈ cs, (c.eval env).toNat % 32 = L.shape.off c ∧ (c.eval env).toNat < 2 ^ 128) ∧
        MemoHold w env m' ∧ m.keys ⊆ m'.keys)
  | _, hm, [] => SlabSound.pure w _ ⟨fun _ h => (by cases h), hm, List.Subset.refl _⟩
  | m, hm, c :: rest => by
    unfold checkBases
    apply (compileE_sound w env L hL m hm c).step; intro r hr
    apply (checkBaseW_sound w (L.shape.off c) (MemShape.off_lt _ _) hr.holds).step; intro _ hb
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
    apply (op1L_sound w env .iszero c hr.holds).step; intro z hz
    obtain ⟨f, _, _, _, rfl, _, _, _, hfv⟩ :=
      hz.flag (Expr.isFlag_eval (e := .op1 .iszero c) rfl env)
    apply (emitRow_sound w _).step; intro _ hrow
    refine (checkConds_sound w env L hL r.2 hr.memo rest).weaken
      fun m' ⟨hr', hm', hk'⟩ => ⟨?_, hm', hr.keys.trans hk'⟩
    intro c' h
    rcases List.mem_cons.mp h with h | h
    · subst h
      rw [eqLin_sat_iff, eval_const] at hrow
      change f.eval w = if d then 0#64 else 1#64 at hrow
      change f.eval w = if U256.eqCheck (c.eval env) 0 = 0 then 0#64 else 1#64 at hfv
      rw [hrow] at hfv
      show decide (c.eval env ≠ 0) = d
      have h10 : (1 : U256) ≠ 0 := by decide
      by_cases h0 : c.eval env = 0 <;> cases d <;> simp [U256.eqCheck, h0, h10] at hfv ⊢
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

theorem mem_mkMems {pub : List WWord} : ∀ {ks vs : Nat} {ls : List (Mem × Option Expr × Nat)}
    {x : Mem × Option Expr × Nat} {kc vc : List SlabLin}, (x, kc, vc) ∈ mkMems pub ks vs ls →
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

theorem mem_mkReqs {pub : List WWord} : ∀ {os ls as : Nat} {rs : List (Mem × Expr × Expr)}
    {x : Mem × Expr × Expr} {oc lc ac : List SlabLin}, (x, oc, lc, ac) ∈ mkReqs pub os ls as rs →
      ∃ j, rs[j]? = some x ∧ oc = chunk pub (os + j) ∧ lc = chunk pub (ls + j) ∧ ac = chunk pub (as + j)
  | _, _, _, [], _, _, _, _, h => by cases h
  | os, ls, as, y :: rs, x, oc, lc, ac, h => by
    simp only [mkReqs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | h
    · exact ⟨0, rfl, by simp, by simp, by simp⟩
    · obtain ⟨j, hj, h1, h2, h3⟩ := mem_mkReqs h
      exact ⟨j + 1, hj, by rw [h1]; congr 1; omega, by rw [h2]; congr 1; omega, by rw [h3]; congr 1; omega⟩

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
  /-- Each published memory word at a multiple of 32 is its memory's 32 bytes from its published
  address (the circuit reads records only at such addresses). -/
  mems : ∀ x kc vc, (x, kc, vc) ∈ mkMems pub P.nmb (P.nmb + P.nm) P.plan.mems →
    linsVal w kc % 32 = 0 → linsVal w vc = (memWord env x.1 (linsVal w kc)).toNat
  /-- Each published request answer is Keccak-256 of its memory's bytes over its published offset
  and length. -/
  reqs : ∀ x oc lc ac, (x, oc, lc, ac) ∈ mkReqs pub P.nrb (P.nrb + P.nr) (P.nrb + 2 * P.nr) P.plan.reqs →
    linsVal w ac = (Bytes.keccak (memBytes env x.1 (linsVal w oc) (linsVal w lc))).toNat

/-- What the circuit then guarantees: the path's checked conditions hold, each published key is
the key the path reads, and each published output is the path's value. -/
structure PathConcl (w : Nat → BitVec 64) (env : Env) (P : PathSpec) (pub : List WWord) : Prop where
  conds : CondsHold env P.conds
  keys : ∀ k kc vc, (k, kc, vc) ∈ mkLoads pub P.nb (P.nb + P.nl) P.plan.loads →
    linsVal w kc = (k.eval env).toNat
  outs : ∀ e c, (e, c) ∈ mkIns pub (P.nb + 2 * P.nl) P.outs → linsVal w c = (e.eval env).toNat
  fins : ∀ e c, (e, c) ∈ mkIns pub P.nf P.fins → linsVal w c = (e.eval env).toNat
  /-- The checked words are below `2^128` with their offsets in the shape. -/
  bases : ∀ c ∈ P.bases, (c.eval env).toNat % 32 = P.shape.off c ∧ (c.eval env).toNat < 2 ^ 128

/-- `PathHyp` with the memory records only of memories at most `T` writes over their root. -/
structure PathHypTo (w : Nat → BitVec 64) (env : Env) (P : PathSpec) (pub : List WWord) (T : Nat) : Prop where
  atoms : InputsHold w env (mkIns pub 0 P.plan.base)
  reads : ∀ k kc vc, (k, kc, vc) ∈ mkLoads pub P.nb (P.nb + P.nl) P.plan.loads →
    (env.store (Nat.toU256 (linsVal w kc))).toNat = linsVal w vc
  defs : DefsHold env P.defs
  cds : ∀ b o kc vc, ((b, o), kc, vc) ∈ mkCds pub P.ncb (P.ncb + P.nc) P.plan.cds →
    (Bytes.toU256 (env.ctx.calldata.sliceD (linsVal w kc + o) 32 0)).toNat = linsVal w vc
  mems : ∀ x kc vc, (x, kc, vc) ∈ mkMems pub P.nmb (P.nmb + P.nm) P.plan.mems → x.1.depth ≤ T →
    linsVal w kc % 32 = 0 → linsVal w vc = (memWord env x.1 (linsVal w kc)).toNat
  reqs : ∀ x oc lc ac, (x, oc, lc, ac) ∈ mkReqs pub P.nrb (P.nrb + P.nr) (P.nrb + 2 * P.nr) P.plan.reqs →
    x.1.depth ≤ T → linsVal w ac = (Bytes.keccak (memBytes env x.1 (linsVal w oc) (linsVal w lc))).toNat

theorem PathHyp.to {w : Nat → BitVec 64} {env : Env} {P : PathSpec} {pub : List WWord}
    (h : PathHyp w env P pub) (T : Nat) : PathHypTo w env P pub T :=
  ⟨h.atoms, h.reads, h.defs, h.cds, fun x kc vc hm _ => h.mems x kc vc hm, fun x oc lc ac hm _ => h.reqs x oc lc ac hm⟩

/-- What the circuit guarantees of its staged checks when the memory records of memories at most
`T` writes over their root are right: every base and output of stage at most `T` is right. -/
structure StagedConcl (w : Nat → BitVec 64) (env : Env) (P : PathSpec) (pub : List WWord) (T : Nat) : Prop where
  bases : ∀ (j s : Nat) (c : Expr), P.bstg[j]? = some s → s ≤ T → P.bases[j]? = some c →
    (c.eval env).toNat % 32 = P.shape.off c ∧ (c.eval env).toNat < 2 ^ 128
  outs : ∀ (j s : Nat) (e : Expr), P.ostg[j]?.join = some s → s ≤ T → P.outs[j]? = some e →
    linsVal w (chunk pub (P.nb + 2 * P.nl + j)) = (e.eval env).toNat

theorem mkIns_get? (pub : List WWord) : ∀ (i : Nat) (es : List Expr) (j : Nat) (e : Expr), es[j]? = some e →
    (mkIns pub i es)[j]? = some (e, chunk pub (i + j))
  | _, [], _, _, h => by cases h
  | i, x :: es, 0, e, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [mkIns]
  | i, x :: es, j + 1, e, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [mkIns, List.getElem?_cons_succ]
    rw [mkIns_get? pub (i + 1) es j e h, show i + 1 + j = i + (j + 1) by omega]

/-- The memory, storage and call data records as the lowering reads them, from the hypotheses up
to `T`. -/
theorem loadsHoldTo (w : Nat → BitVec 64) (P : PathSpec) (pub : List WWord) (hlen : pub.length = P.size)
    (env : Env) (T : Nat) (hyp : PathHypTo w env P pub T) :
    LoadsHold w env ((P.loadsOf pub).upTo T) := by
  have hsize : P.size = 4 * (P.nb + 2 * P.nl + P.outs.length + P.fins.length + 2 * P.nc + 2 * P.nm + 3 * P.nr) := rfl
  have hnf : P.nf = P.nb + 2 * P.nl + P.outs.length := rfl
  have hncb : P.ncb = P.nf + P.fins.length := rfl
  have hnmb : P.nmb = P.ncb + 2 * P.nc := rfl
  have hnrb : P.nrb = P.nmb + 2 * P.nm := rfl
  have hnl : P.nl = P.plan.loads.length := rfl
  refine ⟨fun k kc vc hm => ?_, fun b o kc vc hm => ?_, fun h be d kc vc hm => ?_, fun h x l oc lc ac hm => ?_⟩
  · obtain ⟨j, hj, hkc, hvc, _⟩ := mem_mkLoads hm
    refine ⟨by rw [hkc]; apply chunk_length; rw [hlen, hsize]; omega,
      by rw [hvc]; apply chunk_length; rw [hlen, hsize]; omega, hyp.reads k kc vc hm⟩
  · obtain ⟨j, hj, hkc, hvc⟩ := mem_mkCds hm
    have hjl : j < P.nc := (List.getElem?_eq_some_iff.mp hj).1
    refine ⟨by rw [hkc]; apply chunk_length; rw [hlen, hsize]; omega,
      by rw [hvc]; apply chunk_length; rw [hlen, hsize]; omega, hyp.cds b o kc vc hm⟩
  · obtain ⟨hm, hd⟩ := List.mem_filter.1 hm
    simp only [decide_eq_true_eq] at hd
    obtain ⟨j, hj, hkc, hvc⟩ := mem_mkMems hm
    have hjl : j < P.nm := (List.getElem?_eq_some_iff.mp hj).1
    refine ⟨by rw [hkc]; apply chunk_length; rw [hlen, hsize]; omega,
      by rw [hvc]; apply chunk_length; rw [hlen, hsize]; omega, hyp.mems (h, be, d) kc vc hm hd⟩
  · obtain ⟨hm, hd⟩ := List.mem_filter.1 hm
    simp only [decide_eq_true_eq] at hd
    obtain ⟨j, hj, hoc, hlc, hac⟩ := mem_mkReqs hm
    have hjl : j < P.nr := (List.getElem?_eq_some_iff.mp hj).1
    refine ⟨by rw [hoc]; apply chunk_length; rw [hlen, hsize]; omega,
      by rw [hlc]; apply chunk_length; rw [hlen, hsize]; omega,
      by rw [hac]; apply chunk_length; rw [hlen, hsize]; omega, hyp.reqs (h, x, l) oc lc ac hm hd⟩

theorem mkIns_len (pub : List WWord) (P : PathSpec) (hlen : pub.length = P.size) :
    ∀ e c, (e, c) ∈ mkIns pub (P.nb + 2 * P.nl) P.outs → c.length = 4 := by
  have hsize : P.size = 4 * (P.nb + 2 * P.nl + P.outs.length + P.fins.length + 2 * P.nc + 2 * P.nm + 3 * P.nr) := rfl
  intro e c hm
  obtain ⟨j, hj, hcj, _⟩ := mem_mkIns hm
  rw [hcj]; apply chunk_length; rw [hlen, hsize]; omega

/-- What stage `s` checks: its bases are multiples of 32 below `2^128` and its outputs are right. -/
def StageOk (w : Nat → BitVec 64) (env : Env) (P : PathSpec) (pub : List WWord) (s : Nat) : Prop :=
  (∀ c ∈ selAt (fun j => P.bstg[j]? == some s) 0 P.bases,
    (c.eval env).toNat % 32 = P.shape.off c ∧ (c.eval env).toNat < 2 ^ 128) ∧
  (∀ e c, (e, c) ∈ selAt (fun j => P.ostg[j]?.join == some s) 0 (mkIns pub (P.nb + 2 * P.nl) P.outs) →
    linsVal w c = (e.eval env).toNat)

/-- **The staged passes.** With the records up to `T` right, every stage at most `T` checks what it
checks, and the memo after the stages holds when every stage is at most `T`. Stages run in
increasing order. -/
theorem stagePass_sound (w : Nat → BitVec 64) (P : PathSpec) (pub : List WWord) (hlen : pub.length = P.size)
    (env : Env) (T : Nat) (hLT : LoadsHold w env ((P.loadsOf pub).upTo T)) :
    ∀ (ss : List Nat) (m : Memo), ss.Pairwise (· < ·) → MemoHold w env m →
      SlabSound w (stagePass P pub m ss) (fun m' =>
        (∀ s ∈ ss, s ≤ T → StageOk w env P pub s) ∧ ((∀ s ∈ ss, s ≤ T) → MemoHold w env m'))
  | [], m, _, hm => SlabSound.pure w _ ⟨fun _ h _ => (by cases h), fun _ => hm⟩
  | s :: ss, m, hp, hm => by
    unfold stagePass
    have hp' := List.pairwise_cons.1 hp
    by_cases hs : s ≤ T
    · have hL := hLT.upTo_le hs
      apply (checkBases_sound w env _ hL m hm _).step; intro m1 ⟨hb, hm1, _⟩
      apply (checkOuts_sound w env _ hL m1 hm1 _ (fun e c h => mkIns_len pub P hlen e c (mem_selAt h))).step
      intro m2 ⟨ho, hm2, _⟩
      refine (stagePass_sound w P pub hlen env T hLT ss m2 hp'.2 hm2).weaken fun m' ⟨h1, h2⟩ => ⟨?_, ?_⟩
      · intro s' hs' hle
        rcases List.mem_cons.1 hs' with rfl | hs'
        · exact ⟨hb, ho⟩
        · exact h1 s' hs' hle
      · exact fun hall => h2 fun s' hs' => hall s' (List.mem_cons_of_mem _ hs')
    · refine (SlabSound.trivial w _).weaken fun m' _ => ⟨fun s' hs' hle => ?_, fun hall => ?_⟩
      · rcases List.mem_cons.1 hs' with rfl | hs'
        · exact absurd hle hs
        · exact absurd (Nat.lt_of_lt_of_le (hp'.1 s' hs') hle) (by omega)
      · exact absurd (hall s List.mem_cons_self) hs

theorem StageOk.staged {w : Nat → BitVec 64} {env : Env} {P : PathSpec} {pub : List WWord} {T : Nat}
    (h : ∀ s ∈ List.range P.nstg, s ≤ T → StageOk w env P pub s) : StagedConcl w env P pub T := by
  refine ⟨fun j s c hj hs hc => ?_, fun j s e hj hs he => ?_⟩
  · exact (h s (List.mem_range.2 (P.bstg_lt hj)) hs).1 c
      (get_mem_selAt hc (by rw [Nat.zero_add, hj]; simp))
  · exact (h s (List.mem_range.2 (P.ostg_lt hj)) hs).2 e _
      (get_mem_selAt (mkIns_get? pub _ P.outs j e he) (by rw [Nat.zero_add, hj]; simp))

theorem le_foldl_max {α : Type} (f : α → Nat) : ∀ (l : List α) (a : Nat) (x : α), x ∈ l →
    f x ≤ l.foldl (fun a y => max a (f y)) a
  | [], _, _, h => by cases h
  | y :: l, a, x, h => by
    simp only [List.foldl_cons]
    have hmono : ∀ (l : List α) (b : Nat), b ≤ l.foldl (fun a y => max a (f y)) b := by
      intro l; induction l with
      | nil => intro b; exact Nat.le_refl b
      | cons z l ih => intro b; exact Nat.le_trans (Nat.le_max_left b (f z)) (ih _)
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right a (f x)) (hmono l _)
    · exact le_foldl_max f l _ x h

theorem lowerPath_bodyH_sound (w : Nat → BitVec 64) (P : PathSpec)
    (pub : WVec P.size) (env : Env) (hyp : PathHyp w env P pub.words) :
    SlabSound w (pathBodyH P pub) (fun _ => PathConcl w env P pub.words) := by
  have hlen : pub.words.length = P.size := pub.len_eq
  have hL : LoadsHold w env (P.loadsOf pub.words) := by
    have h := loadsHoldTo w P pub.words hlen env
      (P.plan.reqs.foldl (fun a x => max a x.1.depth) (P.plan.mems.foldl (fun a x => max a x.1.depth) 0)) (hyp.to _)
    have hmono : ∀ (l : List (Mem × Expr × Expr)) (b : Nat), b ≤ l.foldl (fun a x => max a x.1.depth) b := by
      intro l; induction l with
      | nil => intro b; exact Nat.le_refl b
      | cons z l ih => intro b; exact Nat.le_trans (Nat.le_max_left b _) (ih _)
    have hf : (P.loadsOf pub.words).upTo
        (P.plan.reqs.foldl (fun a x => max a x.1.depth) (P.plan.mems.foldl (fun a x => max a x.1.depth) 0)) =
        P.loadsOf pub.words := by
      have h1 : (P.loadsOf pub.words).mem.filter (fun p => decide (p.1.1.depth ≤
          P.plan.reqs.foldl (fun a x => max a x.1.depth) (P.plan.mems.foldl (fun a x => max a x.1.depth) 0))) =
          (P.loadsOf pub.words).mem := List.filter_eq_self.2 fun x hx => by
        obtain ⟨j, hj, -, -⟩ := mem_mkMems hx
        simp only [decide_eq_true_eq]
        exact Nat.le_trans (le_foldl_max (fun x : Mem × Option Expr × Nat => x.1.depth) _ 0 _ (List.mem_of_getElem? hj))
          (hmono _ _)
      have h2 : (P.loadsOf pub.words).req.filter (fun p => decide (p.1.1.depth ≤
          P.plan.reqs.foldl (fun a x => max a x.1.depth) (P.plan.mems.foldl (fun a x => max a x.1.depth) 0))) =
          (P.loadsOf pub.words).req := List.filter_eq_self.2 fun x hx => by
        obtain ⟨j, hj, -, -, -⟩ := mem_mkReqs hx
        simp only [decide_eq_true_eq]
        exact le_foldl_max (fun x : Mem × Expr × Expr => x.1.depth) P.plan.reqs
          (P.plan.mems.foldl (fun a x => max a x.1.depth) 0) x.1 (List.mem_of_getElem? hj)
      unfold Loads.upTo
      rw [h1, h2]
    rwa [hf] at h
  unfold pathBodyH
  apply (defsPass_sound w env _ (hL.upTo 0) P.defs { ins := mkIns pub.words 0 P.plan.base } hyp.atoms
    hyp.defs).step; intro m0 hm0
  apply (stagePass_sound w P pub.words hlen env P.nstg (hL.upTo _) _ m0 List.pairwise_lt_range hm0).step
  intro m1 ⟨hst, hm1⟩
  have hst' : ∀ s ∈ List.range P.nstg, s ≤ P.nstg → StageOk w env P pub.words s := hst
  have hm1 := hm1 fun s hs => Nat.le_of_lt (List.mem_range.1 hs)
  have hsc := StageOk.staged hst'
  apply (checkConds_sound w env _ hL m1 hm1 P.conds).step; intro m2' ⟨hconds, hm2', _⟩
  apply (checkBases_sound w env _ hL m2' hm2' _).step; intro m2 ⟨hbases, hm2, _⟩
  apply (checkOuts_sound w env _ hL m2 hm2 _ (fun e c h => mkIns_len pub.words P hlen e c (mem_selAt h))).step
  intro m3 ⟨houts, hm3, _⟩
  apply (checkOuts_sound w env _ hL m3 hm3 _ ?_).step
  · intro m4 ⟨hkeys, hm4, _⟩
    have hsize : P.size = 4 * (P.nb + 2 * P.nl + P.outs.length + P.fins.length + 2 * P.nc + 2 * P.nm + 3 * P.nr) := rfl
    have hnf : P.nf = P.nb + 2 * P.nl + P.outs.length := rfl
    apply (checkOuts_sound w env _ hL m4 hm4 _ ?_).step
    · intro _ ⟨hfins, _, _⟩
      refine SlabSound.pure w _ ⟨hconds, fun k kc vc hm => ?_, fun e c hm => ?_, hfins, fun c hc => ?_⟩
      · exact hkeys k kc (List.mem_map.mpr ⟨(k, kc, vc), hm, rfl⟩)
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
        cases hs : P.ostg[j]?.join with
        | none => exact houts e c (get_mem_selAt hj (by rw [Nat.zero_add, hs]; rfl))
        | some s =>
          have hl : j < P.outs.length := by
            have := (List.getElem?_eq_some_iff.1 hj).1
            rwa [show (mkIns pub.words (P.nb + 2 * P.nl) P.outs).length = P.outs.length by
              rw [← List.length_map (f := Prod.fst), mkIns_fst]] at this
          have he := mkIns_get? pub.words (P.nb + 2 * P.nl) P.outs j _ (List.getElem?_eq_getElem hl)
          rw [hj, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact hsc.outs j s _ hs (Nat.le_of_lt (P.ostg_lt hs)) (List.getElem?_eq_getElem hl)
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hc
        cases hs : P.bstg[j]? with
        | none => exact hbases c (get_mem_selAt hj (by rw [Nat.zero_add, hs]; rfl))
        | some s => exact hsc.bases j s c hs (Nat.le_of_lt (P.bstg_lt hs)) hj
    · intro e c hm
      obtain ⟨j, hj, hcj, _⟩ := mem_mkIns hm
      rw [hcj]; apply chunk_length; rw [pub.len_eq, hsize]; omega
  · intro e c hm
    simp only [List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨⟨k, kc, vc⟩, hmem, rfl, rfl⟩ := hm
    exact (hL.st k kc vc hmem).1

/-- Read the stage certificates directly from a satisfied path body,
including the case where the table has justified only the prefix through T. -/
theorem stageOk_of_rows (w : Nat → BitVec 64) (P : PathSpec)
    (pub : WVec P.size) (env : Env) (T : Nat) (hyp : PathHypTo w env P pub.words T)
    (st : SlabSt) (rows : ((pathBodyH P pub).run st).2.RowsSat w) :
    ∀ s ∈ List.range P.nstg, s ≤ T → StageOk w env P pub.words s := by
  suffices SlabSound w (pathBodyH P pub)
      (fun _ => ∀ s ∈ List.range P.nstg, s ≤ T → StageOk w env P pub.words s) from this.hold st rows
  have hLT := loadsHoldTo w P pub.words pub.len_eq env T hyp
  unfold pathBodyH
  apply (defsPass_sound w env _ (hLT.upTo_le (Nat.zero_le T)) P.defs { ins := mkIns pub.words 0 P.plan.base }
    hyp.atoms hyp.defs).step; intro m0 hm0
  apply (stagePass_sound w P pub.words pub.len_eq env T hLT _ m0 List.pairwise_lt_range hm0).step
  intro m1 ⟨hst, _⟩
  exact (SlabSound.trivial w _).weaken fun _ _ => hst

/-- **The staged checks from the records up to `T`.** -/
theorem lowerPath_bodyH_staged (w : Nat → BitVec 64) (P : PathSpec)
    (pub : WVec P.size) (env : Env) (T : Nat) (hyp : PathHypTo w env P pub.words T) :
    SlabSound w (pathBodyH P pub) (fun _ => StagedConcl w env P pub.words T) := by
  exact ⟨fun st rows => StageOk.staged (stageOk_of_rows w P pub env T hyp st rows)⟩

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
      NoPub.bind (NoPub.of (checkBaseW_pubIoRev _ _)) fun _ => checkBases_noPub L r.2 rest

theorem checkConds_noPub (L : Loads) : ∀ (m : Memo) (cs : List (Expr × Bool)),
    NoPub (checkConds L m cs)
  | _, [] => NoPub.pure _
  | m, (c, d) :: rest => by
    unfold checkConds
    exact NoPub.bind (compileE_noPub L m c) fun r =>
      NoPub.bind (op1L_noPub .iszero c _) fun _ =>
      NoPub.bind (NoPub.of (emitRow_pubIoRev _)) fun _ => checkConds_noPub L r.2 rest

theorem stagePass_noPub (P : PathSpec) (pub : List WWord) : ∀ (m : Memo) (ss : List Nat),
    NoPub (stagePass P pub m ss)
  | _, [] => NoPub.pure _
  | m, s :: ss => by
    unfold stagePass
    exact NoPub.bind (checkBases_noPub _ _ _) fun _ => NoPub.bind (checkOuts_noPub _ _ _) fun _ =>
      stagePass_noPub P pub _ ss

theorem pathBody_noPub (P : PathSpec) (pub : WVec P.size) : NoPub (pathBody P pub) :=
  NoPub.bind (NoPub.bind (defsPass_noPub _ _ _) fun _ => NoPub.bind (stagePass_noPub _ _ _ _) fun _ =>
    NoPub.bind (checkConds_noPub _ _ _) fun _ =>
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

theorem lowerPath_body_staged (w : Nat → BitVec 64) (P : PathSpec)
    (pub : WVec P.size) (env : Env) (T : Nat) (hyp : PathHypTo w env P pub.words T) :
    SlabSound w (pathBody P pub) (fun _ => StagedConcl w env P pub.words T) :=
  (lowerPath_bodyH_staged w P pub env T hyp).step fun _ h => SlabSound.pure w _ h

/-- **The path circuit's staged statement.** Every witness satisfying the circuit publishes words
`pub` such that, for every environment and bound `T` whose atoms, storage, call data and
definitions agree with them and whose memory records of memories at most `T` writes over their
root are right, every base and output of stage at most `T` is right. -/
theorem lowerPath_staged (w : Nat → BitVec 64) (P : PathSpec) :
    SlabSoundPub w (lowerPath P) (fun pub => pub.vals w)
      (fun pub => ∀ env T, PathHypTo w env P pub.words T → StagedConcl w env P pub.words T) := by
  unfold lowerPath
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w P.size) (fun pub s => pathBody_noPub P pub s)
    (fun pub s => by rw [pathBody_run]) ?_
  intro pub _
  refine (SlabSound.and (⟨fun s _ => pathBody_run P pub s⟩ : SlabSound w _ (fun r => r = pub))
    (SlabSound.forall_imp (ι := Env × Nat) (H := fun i => PathHypTo w i.1 P pub.words i.2)
      fun i hyp => lowerPath_body_staged w P pub i.1 i.2 hyp)).weaken ?_
  rintro r ⟨rfl, h⟩
  exact fun env T hyp => h (env, T) hyp

#assert_std_axioms lowerPath_bodyH_sound lowerPath_body_sound lowerPath_sound lowerPath_staged

end Dreggference.Evm.Sym
