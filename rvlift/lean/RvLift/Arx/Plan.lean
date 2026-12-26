import RvLift.Arx.Port
import Dsig.Compiler.SlabPlan
import Dsig.Tooth

/-!
# A whole run as a sequence of lifted instances

A guest's run from its ELF's initial state is cut into **instances**: each is one lifted region
(`RvLift.Arx.lift`), proved by one `ArxCo` instance of its program; a loop body (unrolled) is the
same region for many instances in a row. Between instances the receiver knows the machine state
only abstractly (`AState`): the pc, and for each register and each store record either a constant
or an output word of an earlier instance (`Dsig.Compiler.SlabPlan.AVal`, the plan protocol's:
`AVal.out k q` is output `q` of instance `k`, read in the instances' outputs `Outs`). Every byte of
memory that no record holding an output word covers is a constant the receiver knows
(`AState.byteC`): the ELF's image under the constant stores.

A **plan** (`Seg` list) says how the run is cut: per segment the region (pc, length, branch
directions), how many instances in a row run it, the input words its program reads (`srcs`), the
registers it takes as constants (`known`) and the bytes it does not take as constants (`drop`).
The plan is a plan of the protocol `Dsig.Compiler.SlabPlan`: a segment is a region of the segment
tier, whose `next` is `segNext`, and what the receiver computes from the ELF and the plan is
`Tier.expand` of it from `AState.init`. `segNext` lifts the segment's region
once, with the constants of the abstract state where the segment starts (`segCfg`), and for each
instance checks that the abstract state agrees with the constants the program was lifted with
(`AState.check`), computes where each input word comes from (`AState.links`: a constant or an
earlier output word, which the proof's wiring enforces), the output words it pins (`AState.pins`: condition registers to `1`) and the abstract state after it
(`AState.next`).

**Private input and public output.** The bytes a run writes are words of the instances
(`AState.out`), so a plan does not depend on what is written: the key's public words are those words
(`RvLift.Arx.rvKey`). The bytes a run reads are free words: a `read` call is a region of its own
(`Piece.read`, `readNext`), one instance with no operation whose port words are the input's next
eight-byte words, stored at the buffer (`readRecs`). `AState.inp` lists them in the order they were
read; nothing else of the key names them, and `RvLift.Arx.tier_run` says some input holds them.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig.Compiler.Arx
open Dsig.Compiler.SlabPlan (AVal Outs Inst)

/-- A port access as the receiver names its words: the key, the word read, the word written. -/
structure AAcc where
  key : AVal
  rd : AVal
  wr : AVal
  deriving DecidableEq, Repr

/-- The access's words under the instances' outputs `W`. -/
def AAcc.eval (W : Outs) (x : AAcc) : PW := ⟨x.key.eval W, x.rd.eval W, x.wr.eval W⟩

structure AState where
  pc : Word
  /-- Registers `x0 … x31`. -/
  regs : List AVal
  /-- The stores since the last time the stores went into the port (or the start), newest last,
  over the port's cells. -/
  log : List (Rec AVal)
  /-- The public output written so far, each byte the low byte of a word. -/
  out : List AVal := []
  /-- Every port access so far, in order. -/
  acc : List AAcc := []
  /-- The private input read so far, eight bytes a word. -/
  inp : List AVal := []
  deriving DecidableEq, Repr

def AState.reg (A : AState) (r : Reg) : AVal := if r = 0 then .const 0 else A.regs.getD r.val (.const 0)

/-- The abstract state at the ELF's entry: every register a constant (`initState`), no stores. -/
def AState.init (e : Elf) : AState where
  pc := e.entry.toBitVec
  regs := (List.range 32).map fun i => if i = 2 then .const ABI.initialSp else .const 0
  log := []

/-- The image's byte at `x` when no port access may have written it: before the first access, or
a byte of a non-writable segment (the port holds no cell with one). -/
def AState.imageC (e : Elf) (A : AState) (x : Word) : Option (BitVec 8) :=
  if A.acc.isEmpty || (e.romByte x).isSome then some (e.imageByte x) else none

/-- The byte at `x` when the receiver knows it: the newest store covering it when that store's
value is a constant, the image's byte when no store covers it and no port access may have
written it. -/
def AState.byteC (e : Elf) (A : AState) (x : Word) : Option (BitVec 8) :=
  match A.log.reverse.find? (·.covers x) with
  | some r => match r.y with
    | .const c => some (byteOf c (x - r.a).toNat)
    | .out .. => none
  | none => A.imageC e x

/-- Where an input word comes from: a register's value; for eight bytes of memory, a constant when
the receiver knows all eight, else the value of an eight-byte store at exactly that address. -/
def AState.srcOf (e : Elf) (A : AState) : Src → Option AVal
  | .reg r => some (A.reg r)
  | .mem a =>
    if (List.range 8).all fun i => (A.byteC e (a + BitVec.ofNat 64 i)).isSome then
      some (.const (Mem.read64 (fun x => (A.byteC e x).getD 0) a))
    else match A.log.reverse.find? (·.overlaps a 8) with
      | some r => if r.a = a ∧ r.w = .sd then some r.y else none
      | none => none

/-- The input words' sources (`none` when one has none). -/
def AState.links (e : Elf) (A : AState) (srcs : List Src) : Option (List AVal) :=
  if srcs.all (fun x => (A.srcOf e x).isSome) then some (srcs.map fun x => (A.srcOf e x).getD (.const 0)) else none

/-- `AState.links` with each source computed once. -/
def AState.linksF (e : Elf) (A : AState) (srcs : List Src) : Option (List AVal) := srcs.mapM (A.srcOf e)

@[csimp] theorem AState.links_eq_F : @AState.links = @AState.linksF := by
  funext e A srcs
  simp only [AState.links, AState.linksF]
  induction srcs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, ← ih]
    cases hx : A.srcOf e x with
    | none => simp [hx]
    | some y =>
      by_cases h : xs.all (fun x => (A.srcOf e x).isSome) = true
      · simp [hx, h]
      · simp [hx, h]

/-! ## A segment of the plan -/

/-- `reps` instances in a row of the region of `n` steps (instructions, or forks with their arms) from `pc` along `dirs`, with input
words `srcs`, constant registers `known`, and the bytes `drop` not taken as constants. -/
structure Seg where
  pc : Word
  n : Nat
  dirs : List Bool
  reps : Nat
  srcs : List Src
  known : List (Reg × Word)
  drop : List Word
  /-- How many port reads the region's program takes as inputs after `srcs`. -/
  nport : Nat := 0
  /-- The stores before an instance that its first port access writes into the port: ranges
  (address, width) holding every store record an instance starts with. -/
  carry : List (Word × SWidth) := []
  /-- The branches lifted with both of their arms. -/
  forks : List Fork := []
  deriving Repr

/-! ## The stores' bytes in a table -/

/-- Byte `i` of a store as the receiver knows it: of a constant, that constant's byte. -/
def recByte (r : Rec AVal) (i : Nat) : Option (BitVec 8) :=
  match r.y with
  | .const c => some (byteOf c i)
  | .out .. => none

/-- Insert the bytes of `r`, by address. -/
def insRec (m : Std.HashMap Nat (Option (BitVec 8))) (r : Rec AVal) : Std.HashMap Nat (Option (BitVec 8)) :=
  (List.range r.w.bytes).foldl (fun m i => m.insert ((r.a.toNat + i) % 2 ^ 64) (recByte r i)) m

/-- Every store's bytes by address, the newest store's where they share one. -/
def recMap (log : List (Rec AVal)) : Std.HashMap Nat (Option (BitVec 8)) := log.foldl insRec {}

theorem insRec_get_aux (r : Rec AVal) (x : Word) :
    ∀ (n : Nat) (m : Std.HashMap Nat (Option (BitVec 8))), n ≤ 8 →
      ((List.range n).foldl (fun m i => m.insert ((r.a.toNat + i) % 2 ^ 64) (recByte r i)) m)[x.toNat]? =
        if (x - r.a).toNat < n then some (recByte r (x - r.a).toNat) else m[x.toNat]?
  | 0, m, _ => by simp
  | n + 1, m, hn => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Std.HashMap.getElem?_insert,
      insRec_get_aux r x n m (by omega)]
    have hx := x.isLt; have ha := r.a.isLt
    by_cases he : (x - r.a).toNat = n
    · have : ((r.a.toNat + n) % 2 ^ 64 == x.toNat) = true := by
        simp only [beq_iff_eq]
        simp only [BitVec.toNat_sub] at he
        omega
      have h2 : n < n + 1 := by omega
      simp only [this, ite_true, he, h2]
    · have : ((r.a.toNat + n) % 2 ^ 64 == x.toNat) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        simp only [BitVec.toNat_sub] at he
        omega
      simp only [this, Bool.false_eq_true, ite_false]
      by_cases hl : (x - r.a).toNat < n
      · have h2 : (x - r.a).toNat < n + 1 := by omega
        simp only [hl, h2, ite_true]
      · have h2 : ¬ (x - r.a).toNat < n + 1 := by omega
        simp only [hl, h2, ite_false]

theorem recMap_get_aux (x : Word) :
    ∀ (log : List (Rec AVal)) (m : Std.HashMap Nat (Option (BitVec 8))),
      (log.foldl insRec m)[x.toNat]? = match log.reverse.find? (·.covers x) with
        | some r => some (recByte r (x - r.a).toNat)
        | none => m[x.toNat]?
  | [], m => by simp
  | r :: l, m => by
    rw [List.foldl_cons, recMap_get_aux x l, List.reverse_cons, List.find?_append]
    cases hf : l.reverse.find? (·.covers x) with
    | some r' => rfl
    | none =>
      have hb : r.w.bytes ≤ 8 := by cases r.w <;> decide
      simp only [Option.none_or, List.find?_cons, List.find?_nil, insRec, insRec_get_aux r x r.w.bytes m hb]
      cases hc : r.covers x
      · have : ¬ (x - r.a).toNat < r.w.bytes := by simpa [Rec.covers] using hc
        simp only [hc, this, Bool.false_eq_true, ite_false]
      · have : (x - r.a).toNat < r.w.bytes := by simpa [Rec.covers] using hc
        simp only [hc, this, ite_true]

/-- `byteC` read off the table of the stores' bytes. -/
theorem byteC_map (e : Elf) (A : AState) (x : Word) :
    A.byteC e x = match (recMap A.log)[x.toNat]? with
      | some v => v
      | none => A.imageC e x := by
  rw [recMap, recMap_get_aux, Std.HashMap.getElem?_empty]
  unfold AState.byteC
  cases A.log.reverse.find? (·.covers x) with
  | some r => cases hy : r.y <;> simp [recByte, hy]
  | none => rfl

/-- The lifter's configuration for a segment that starts in state `A`: the ELF's code, and as
read-only bytes every byte `A` knows except `drop` (`byteC`, read off the stores' table built once);
for the port, the segment's carried ranges, the bytes of non-writable segments, and the segment's port reads. -/
def segCfg (e : Elf) (A : AState) (g : Seg) : Cfg :=
  let M := recMap A.log
  { code := e.codeWord
    rom := fun x => if g.drop.contains x then none else match M[x.toNat]? with
      | some v => v
      | none => A.imageC e x
    srcs := g.srcs
    known := g.known
    carry := g.carry
    ro := fun x => (e.romByte x).isSome
    nport := g.nport
    forks := g.forks }

/-- `L` with its final registers in a table (the lifter's register file is a chain of one
closure per write) and its read-only addresses without repeats, which `expand` reads once per
instance. -/
def Lifted.flat (L : Lifted) : Lifted :=
  let regs := regArr L.fin.regs
  { L with fin := { L.fin with regs := fun r => regs[r.val]!, roms := L.fin.roms.toList.eraseDups.toArray } }

/-- The bytes from the lowest to the end of the highest instruction a region fetched: the first
byte and the count. Each instruction's four bytes lie inside it. -/
def codeSpan (pcs : Array Word) : Word × Nat :=
  match pcs[0]? with
  | none => (0, 0)
  | some p0 =>
    let lo := pcs.foldl (fun m p => if p.toNat < m.toNat then p else m) p0
    let hi := pcs.foldl (fun m p => if m.toNat < p.toNat then p else m) p0
    (lo, hi.toNat - lo.toNat + 4)

/-- A carried range holds every byte of the record. -/
def carries (r : Rec AVal) (p : Word × SWidth) : Bool := decide ((r.a - p.1).toNat + r.w.bytes ≤ p.2.bytes)

/-- The receiver's checks before an instance of `L`, lifted with `cfg`: the pc, the known
registers' constants, no store sharing a byte with the span of the code the region fetched, and
each byte the program took as a constant known to be that constant; after a port access, every
fetched byte in a non-writable segment (no port write reaches it); when the region writes the stores
into the port, every store record held by one of its carried ranges. -/
def AState.check (e : Elf) (A : AState) (cfg : Cfg) (L : Lifted) (pc : Word) : Bool :=
  let (lo, len) := codeSpan L.fin.pcs
  A.pc == pc && cfg.known.all (fun p => A.reg p.1 == .const p.2) &&
    A.log.all (fun r => !r.overlaps lo len) &&
    L.fin.roms.all (fun x => (cfg.rom x).isSome && A.byteC e x == cfg.rom x) &&
    (A.acc.isEmpty || L.fin.pcs.all fun p => (List.range 4).all fun i => (e.romByte (p + BitVec.ofNat 64 i)).isSome) && (!L.fin.flushed || A.log.all fun r => cfg.carry.any (carries r))

/-- `AState.check` with the stores' bytes in a table built once (`byteC_map`). -/
def AState.checkF (e : Elf) (A : AState) (cfg : Cfg) (L : Lifted) (pc : Word) : Bool :=
  let (lo, len) := codeSpan L.fin.pcs
  let M := recMap A.log
  A.pc == pc && cfg.known.all (fun p => A.reg p.1 == .const p.2) &&
    A.log.all (fun r => !r.overlaps lo len) &&
    L.fin.roms.all (fun x => (cfg.rom x).isSome &&
      (match M[x.toNat]? with
        | some v => v
        | none => A.imageC e x) == cfg.rom x) &&
    (A.acc.isEmpty || L.fin.pcs.all fun p => (List.range 4).all fun i => (e.romByte (p + BitVec.ofNat 64 i)).isSome) && (!L.fin.flushed || A.log.all fun r => cfg.carry.any (carries r))

@[csimp] theorem AState.check_eq_F : @AState.check = @AState.checkF := by
  funext e A cfg L pc
  simp only [AState.check, AState.checkF, byteC_map]

/-- What the receiver knows of a value of the region's final state after instance `k`: a constant,
an output word of the instance, or a register the region did not touch. -/
def symA (L : Lifted) (k : Nat) (A : AState) : Sym → Option AVal
  | .const c => some (.const c)
  | .reg i _ => if i ∈ L.prog.outputs then some (.out k (L.prog.outputs.idxOf i)) else none
  | .init r => some (A.reg r)
  | .off .. => none

/-- A port access of instance `k` of `L` as the receiver names its words: the key's and the written
word's output words, and the port-read word (the instance's word after its outputs). -/
def accA (L : Lifted) (k : Nat) (x : PA) : AAcc :=
  let rd : AVal := .out k (L.prog.outputs.length + (x.rd - L.cfg.srcs.length))
  ⟨.out k (L.prog.outputs.idxOf x.key), rd, match x.wr with
    | some w => .out k (L.prog.outputs.idxOf w)
    | none => rd⟩

/-- The abstract state after instance `k` of `L`: stores of earlier instances that the instance
overwrote entirely are dropped, and all of them when the instance wrote the stores into the port;
its port accesses and the bytes it wrote are appended. -/
def AState.next (L : Lifted) (k : Nat) (A : AState) : Option AState :=
  if (List.finRange 32).all (fun r => (symA L k A (L.fin.rd r)).isSome) &&
      L.fin.log.all (fun r => (symA L k A r.y).isSome) &&
      L.fin.out.all (fun y => (symA L k A y).isSome) &&
      L.fin.acc.all (fun x => L.prog.outputs.contains x.key && x.wr.all L.prog.outputs.contains) then
    some { pc := L.fin.pc
           regs := (List.range 32).map fun i => if h : i < 32 then (symA L k A (L.fin.rd ⟨i, h⟩)).getD (.const 0)
             else .const 0
           log := (if L.fin.flushed then [] else A.log.filter (fun r => !L.fin.log.any (r.within ·))) ++
             L.fin.log.map fun r => { r with y := (symA L k A r.y).getD (.const 0) }
           out := A.out ++ L.fin.out.toList.map fun y => (symA L k A y).getD (.const 0)
           acc := A.acc ++ L.fin.acc.toList.map (accA L k)
           inp := A.inp }
  else none

/-- The output words the receiver pins: each condition register to `1`. -/
def AState.pins (L : Lifted) : List (Nat × Word) := (List.range L.fin.conds.size).map (·, 1)

/-! ## A read of the private input -/

/-- The records of the words `vs` stored from `a` on, eight bytes each. -/
def readRecs (a : Word) : List AVal → List (Rec AVal)
  | [] => []
  | v :: vs => ⟨a, .sd, v⟩ :: readRecs (a + 8) vs

/-- The instruction at `A`'s pc is the one the ELF holds there: no store shares a byte with it, and
once the plan made a port access it lies in a non-writable segment. -/
def AState.fetches (e : Elf) (A : AState) (i : Instr) : Bool :=
  aligned2 A.pc && decodeWord (e.codeWord A.pc) == some (i, 4) && (A.log.all fun r => !r.overlaps A.pc 4) &&
    (A.acc.isEmpty || (List.range 4).all fun i => (e.romByte (A.pc + BitVec.ofNat 64 i)).isSome)

/-- The words a `read` region's one instance takes from the input. -/
def readWords (k m : Nat) : List AVal := (List.range m).map (.out k ·)

/-- **A `read` call of `8 * m` bytes** at a buffer whose address `A` knows: one instance, of the
program with no operation and no output whose `m` inputs are free; the state after it holds them at
the buffer, and their count of bytes in `a0`. -/
def readNext (e : Elf) (A : AState) (k m : Nat) : Option (AState × List (Inst (Prog 64 × Nat))) :=
  if A.fetches e .ecall && A.reg ABI.regA7 == .const ABI.callRead && A.reg ABI.regA0 == .const 0 &&
      A.reg ABI.regA2 == .const (BitVec.ofNat 64 (8 * m)) && decide (8 * m < 2 ^ 64) then
    match A.reg ABI.regA1 with
    | .const a => some ({ A with
        pc := A.pc + 4
        regs := (List.range 32).map fun i => if i = 10 then .const (BitVec.ofNat 64 (8 * m)) else A.regs.getD i (.const 0)
        log := A.log ++ readRecs a (readWords k m)
        inp := A.inp ++ readWords k m }, [⟨(⟨m, [], []⟩, m), [], []⟩])
    | .out .. => none
  else none

/-! ## The whole plan -/

/-- `reps` instances of `L` from instance number `k` in state `A`: each one's program, the sources of
its input words and its pinned output words, and the abstract state after them. -/
def expandReps (e : Elf) (g : Seg) (cfg : Cfg) (L : Lifted) :
    Nat → Nat → AState → Option (AState × List (Inst (Prog 64 × Nat)))
  | 0, _, A => some (A, [])
  | r + 1, k, A =>
    if A.check e cfg L g.pc then
      match A.links e g.srcs, A.next L k with
      | some ls, some A' =>
        (expandReps e g cfg L r (k + 1) A').map fun res => (res.1, ⟨(L.prog, g.nport), ls, AState.pins L⟩ :: res.2)
      | _, _ => none
    else none

/- In a repeated region only the *emptiness* of the access history affects the next
checks. Keep the two incoming lists untouched and accumulate just this segment's
suffixes. The one-element view below also covers the transition from no accesses
to a first access, when the rules for image bytes and fetched code change. -/

private def finishHistory {α : Type} (xs : List α) (ys : Array α) : List α :=
  if ys.isEmpty then xs else xs ++ ys.toList

private theorem finishHistory_eq {α : Type} (xs : List α) (ys : Array α) :
    finishHistory xs ys = xs ++ ys.toList := by
  unfold finishHistory
  split
  · rename_i h
    rw [Array.isEmpty_iff.mp h]
    simp
  · rfl

private def AState.finishReps (A : AState) (out : Array AVal) (acc : Array AAcc) : AState :=
  { A with out := finishHistory A.out out, acc := finishHistory A.acc acc }

private def AState.checkView (A : AState) (acc : Array AAcc) : AState :=
  { A with acc := acc[0]?.toList ++ A.acc }

private theorem checkView_empty (xs : List AAcc) (ys : Array AAcc) :
    (ys[0]?.toList ++ xs).isEmpty = (xs ++ ys.toList).isEmpty := by
  cases ys with | mk ys => cases xs <;> cases ys <;> rfl

private theorem checkView_check (e : Elf) (cfg : Cfg) (L : Lifted) (pc : Word)
    (A : AState) (out : Array AVal) (acc : Array AAcc) :
    (A.checkView acc).check e cfg L pc = (A.finishReps out acc).check e cfg L pc := by
  simp only [AState.check, AState.byteC, AState.imageC, AState.reg, AState.checkView,
    AState.finishReps, finishHistory_eq, checkView_empty]

private theorem checkView_links (e : Elf) (srcs : List Src) (A : AState) (out : Array AVal)
    (acc : Array AAcc) :
    (A.checkView acc).links e srcs = (A.finishReps out acc).links e srcs := by
  have hs : (A.checkView acc).srcOf e = (A.finishReps out acc).srcOf e := by
    funext s
    cases s <;> simp only [AState.srcOf, AState.byteC, AState.imageC, AState.reg,
      AState.checkView, AState.finishReps, finishHistory_eq, checkView_empty]
  simp only [AState.links, hs]

/-- Starting with empty histories gives exactly the new entries from this instance. -/
private theorem finishReps_next (L : Lifted) (k : Nat) (A : AState)
    (out : Array AVal) (acc : Array AAcc) :
    (A.finishReps out acc).next L k =
      ({ A with out := [], acc := [] }.next L k).map fun (B : AState) =>
        AState.finishReps { B with out := A.out, acc := A.acc } (out ++ B.out) (acc ++ B.acc) := by
  have hs : symA L k (A.finishReps out acc) = symA L k { A with out := [], acc := [] } := by
    funext s
    cases s <;> rfl
  simp only [AState.next, hs]
  split <;> simp [AState.finishReps, finishHistory_eq, List.append_assoc]

private def expandRepsLoop (e : Elf) (g : Seg) (cfg : Cfg) (L : Lifted) :
    Nat → Nat → AState → Array AVal → Array AAcc → Array (Inst (Prog 64 × Nat)) →
      Option (AState × List (Inst (Prog 64 × Nat)))
  | 0, _, A, out, acc, done => some (A.finishReps out acc, done.toList)
  | r + 1, k, A, out, acc, done =>
    let view := A.checkView acc
    if view.check e cfg L g.pc then
      match view.links e g.srcs, { A with out := [], acc := [] }.next L k with
      | some ls, some B =>
        expandRepsLoop e g cfg L r (k + 1) { B with out := A.out, acc := A.acc }
          (out ++ B.out) (acc ++ B.acc) (done.push ⟨(L.prog, g.nport), ls, AState.pins L⟩)
      | _, _ => none
    else none

private theorem expandRepsLoop_eq (e : Elf) (g : Seg) (cfg : Cfg) (L : Lifted)
    (r k : Nat) (A : AState) (out : Array AVal) (acc : Array AAcc)
    (done : Array (Inst (Prog 64 × Nat))) :
    expandRepsLoop e g cfg L r k A out acc done =
      (expandReps e g cfg L r k (A.finishReps out acc)).map fun res =>
        (res.1, done.toList ++ res.2) := by
  induction r generalizing k A out acc done with
  | zero => simp [expandRepsLoop, expandReps]
  | succ r ih =>
    simp only [expandRepsLoop, expandReps, ← checkView_check, ← checkView_links, finishReps_next]
    split
    · cases (A.checkView acc).links e g.srcs <;>
        cases ({ A with out := [], acc := [] } : AState).next L k <;>
        simp [ih, List.append_assoc, Function.comp_def]
    · rfl

/-- Expand tail-recursively, materializing the output, accesses and instances once. -/
def expandRepsArray (e : Elf) (g : Seg) (cfg : Cfg) (L : Lifted) (r k : Nat) (A : AState) :=
  expandRepsLoop e g cfg L r k A #[] #[] #[]

@[csimp] theorem expandReps_eq_array : @expandReps = @expandRepsArray := by
  funext e g cfg L r k A
  simp [expandRepsArray, expandRepsLoop_eq, AState.finishReps, finishHistory_eq]

/-- Discarding the first new port access would let the next instance read a
non-ROM byte as a constant from the initial image. -/
#tooth first_access_changes_image :
    ∀ (e : Elf) (x : Word) (a : AAcc),
      (AState.init e).imageC e x = some (e.imageByte x) ∧
      (((AState.init e).checkView #[a]).imageC e x = none ↔ e.romByte x = none) := by
  intro e x a
  cases h : e.romByte x <;> simp [AState.checkView, AState.init, AState.imageC, h]

#assert_std_axioms expandReps_eq_array first_access_changes_image

instance : Inhabited (Inst (Prog 64 × Nat)) := ⟨⟨(⟨0, [], []⟩, 0), [], []⟩⟩

/-- **One segment of the plan**, from instance number `k` in state `A`: its region lifted once with
every constant `A` knows (`segCfg`), then `reps` instances of the lifted program. This is the
segment tier's `next` at a segment (`RvLift.Arx.liftTier`); a plan's instances are `Tier.expand` of it from
`AState.init`. -/
def segNext (e : Elf) (A : AState) (k : Nat) (g : Seg) :
    Option (AState × List (Inst (Prog 64 × Nat))) :=
  let cfg := segCfg e A g
  match lift cfg g.pc g.n g.dirs with
  | some L => expandReps e g cfg L.flat g.reps k A
  | none => none

/-- A region of a plan: a segment, or a `read` call of that many eight-byte words. -/
inductive Piece where
  | seg (g : Seg)
  | read (words : Nat)
  deriving Repr

/-- One region of the plan, from instance number `k` in state `A`. -/
def Piece.next (e : Elf) (A : AState) (k : Nat) : Piece → Option (AState × List (Inst (Prog 64 × Nat)))
  | .seg g => segNext e A k g
  | .read m => readNext e A k m

/-- The abstract state at the end of a plan is the exit call with code `0`. -/
def AState.exits (e : Elf) (A : AState) : Bool :=
  A.fetches e .ecall && A.reg ABI.regA7 == .const ABI.callExit && A.reg ABI.regA0 == .const 0

end RvLift.Arx
