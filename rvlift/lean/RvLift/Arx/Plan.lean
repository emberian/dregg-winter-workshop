import RvLift.Arx.Port
import Dsig.Compiler.SlabPlan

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
earlier output word, which the proof's wiring enforces), the output words it pins (`AState.pins`:
condition registers to `1`, output bytes to the public output) and the abstract state after it
(`AState.next`).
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
  /-- How many bytes of the public output have been written. -/
  outLen : Nat
  /-- Every port access so far, in order. -/
  acc : List AAcc := []
  deriving DecidableEq, Repr

def AState.reg (A : AState) (r : Reg) : AVal := if r = 0 then .const 0 else A.regs.getD r.val (.const 0)

/-- The abstract state at the ELF's entry: every register a constant (`initState`), no stores. -/
def AState.init (e : Elf) : AState where
  pc := e.entry.toBitVec
  regs := (List.range 32).map fun i => if i = 2 then .const ABI.initialSp else .const 0
  log := []
  outLen := 0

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

/-- `reps` instances in a row of the region of `n` instructions from `pc` along `dirs`, with input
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
    nport := g.nport }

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
its port accesses are appended. -/
def AState.next (L : Lifted) (k : Nat) (A : AState) : Option AState :=
  if (List.finRange 32).all (fun r => (symA L k A (L.fin.rd r)).isSome) &&
      L.fin.log.all (fun r => (symA L k A r.y).isSome) &&
      L.fin.acc.all (fun x => L.prog.outputs.contains x.key && x.wr.all L.prog.outputs.contains) then
    some { pc := L.fin.pc
           regs := (List.range 32).map fun i => if h : i < 32 then (symA L k A (L.fin.rd ⟨i, h⟩)).getD (.const 0)
             else .const 0
           log := (if L.fin.flushed then [] else A.log.filter (fun r => !L.fin.log.any (r.within ·))) ++
             L.fin.log.map fun r => { r with y := (symA L k A r.y).getD (.const 0) }
           outLen := A.outLen + L.fin.out.size
           acc := A.acc ++ L.fin.acc.toList.map (accA L k) }
  else none

/-- The output words the receiver pins: each condition register to `1`, and each output byte the
region computed to the public byte at its place. Output bytes that are constants are checked here. -/
def AState.pins (L : Lifted) (A : AState) (pub : List (BitVec 8)) : Option (List (Nat × Word)) :=
  let outs := L.fin.out.toList.zipIdx
  if A.outLen + L.fin.out.size ≤ pub.length &&
      outs.all (fun (y, k) => match y with
        | .const c => c.setWidth 8 == pub.getD (A.outLen + k) 0
        | .reg i _ => i ∈ L.prog.outputs
        | _ => false) then
    some ((List.range L.fin.conds.size).map (fun q => (q, 1)) ++
      outs.filterMap fun (y, k) => match y with
        | .reg i _ => some (L.prog.outputs.idxOf i, (pub.getD (A.outLen + k) 0).setWidth 64)
        | _ => none)
  else none

/-! ## The whole plan -/

/-- `reps` instances of `L` from instance number `k` in state `A`: each one's program, the sources of
its input words and its pinned output words, and the abstract state after them. -/
def expandReps (e : Elf) (pub : List (BitVec 8)) (g : Seg) (cfg : Cfg) (L : Lifted) :
    Nat → Nat → AState → Option (AState × List (Inst (Prog 64 × Nat)))
  | 0, _, A => some (A, [])
  | r + 1, k, A =>
    if A.check e cfg L g.pc then
      match A.links e g.srcs, A.pins L pub, A.next L k with
      | some ls, some ps, some A' =>
        (expandReps e pub g cfg L r (k + 1) A').map fun res => (res.1, ⟨(L.prog, g.nport), ls, ps⟩ :: res.2)
      | _, _, _ => none
    else none

instance : Inhabited (Inst (Prog 64 × Nat)) := ⟨⟨(⟨0, [], []⟩, 0), [], []⟩⟩

/-- **One segment of the plan**, from instance number `k` in state `A`: its region lifted once with
every constant `A` knows (`segCfg`), then `reps` instances of the lifted program. This is the
segment tier's `next` (`RvLift.Arx.liftTier`); a plan's instances are `Tier.expand` of it from
`AState.init`. -/
def segNext (e : Elf) (pub : List (BitVec 8)) (A : AState) (k : Nat) (g : Seg) :
    Option (AState × List (Inst (Prog 64 × Nat))) :=
  let cfg := segCfg e A g
  match lift cfg g.pc g.n g.dirs with
  | some L => expandReps e pub g cfg L.flat g.reps k A
  | none => none

/-- The abstract state at the end of a plan is the exit call with code `0`, all of `pub` written. -/
def AState.exits (e : Elf) (A : AState) (pub : List (BitVec 8)) : Bool :=
  aligned2 A.pc && decodeWord (e.codeWord A.pc) == some (.ecall, 4) && A.reg ABI.regA7 == .const ABI.callExit &&
    A.reg ABI.regA0 == .const 0 && A.outLen == pub.length &&
    (A.log.all fun r => !r.overlaps A.pc 4) && (A.acc.isEmpty || (List.range 4).all fun i => (e.romByte (A.pc + BitVec.ofNat 64 i)).isSome)

end RvLift.Arx
