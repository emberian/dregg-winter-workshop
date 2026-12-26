-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Fallback

namespace RvLift.Cfg
open RvLift.Isa

def TextRow.fall (r : TextRow) : Word := r.pc + r.len
def TextRow.target (r : TextRow) : Word := r.pc + (unpack r.ins).imm

def TextRow.slow (r : TextRow) : Bool :=
  match (unpack r.ins).op with
  | .m .div | .m .rem | .m .divu | .m .remu
  | .mw .divw | .mw .remw | .mw .divuw | .mw .remuw
  | .jalr | .ecall | .ebreak => true
  | _ => false

def TextRow.linear (r : TextRow) : Bool :=
  match r.ins with
  | .branch .. | .jal .. => false
  | _ => !r.slow

structure Diamond where
  left : List TextRow
  right : List TextRow
  joinPc : Word

structure Superblock where
  leader : Word
  body : List TextRow
  fork : Option Diamond := none

def Superblock.count (b : Superblock) : Nat :=
  b.body.length + (b.fork.map fun f => f.left.length + f.right.length).getD 0

/-- Check adjacency as well as instruction class. A decoding hole anywhere
inside an arm prevents fusion. The optional JAL in the left arm skips the
right arm. The branch itself is the final instruction of the body. -/
def armEnd (pc : Word) (arm : List TextRow) : Option Word := do
  let mut next := pc
  for r in arm do
    guard (r.pc == next && r.linear)
    next := r.fall
  return next

def diamond? (r : TextRow) (tail : List TextRow) : Option Diamond := do
  let .branch .. := r.ins | none
  guard (r.fall < r.target)
  let left := tail.takeWhile (·.pc < r.target)
  let last ← left.getLast?
  guard (last.fall == r.target)
  if let .jal 0 _ := last.ins then
    guard (last.target > r.target)
    guard ((← armEnd r.fall left.dropLast) == last.pc)
    let right := (tail.drop left.length).takeWhile (·.pc < last.target)
    guard ((← armEnd r.target right) == last.target)
    return ⟨left,right,last.target⟩
  guard ((← armEnd r.fall left) == r.target)
  return ⟨left,[],r.target⟩

/-- The full text table also includes possible entry at the second parcel
of a 32-bit instruction. Only the linear sweep owns static regions. Any
other entry (including entry mid-block) can use R_step. -/
def sweep (text : List TextRow) : List TextRow := Id.run do
  let mut next := 0
  let mut rows := #[]
  for r in text do
    if r.pc.toNat < next then continue
    rows := rows.push r
    next := r.pc.toNat + r.len.toNat
  return rows.toList

def blocksOf (entry : Word) (text : List TextRow) : Array Superblock := Id.run do
  let rows := sweep text
  let mut cut : Std.HashSet Word := {entry}
  for r in rows do
    match r.ins with
    | .branch .. | .jal .. => cut := cut.insert r.target
    | _ => pure ()
  let mut result := #[]
  let mut rest := rows
  for _ in [:rows.length] do
    let h :: _ := rest | break
    if h.slow then
      rest := rest.drop 1
      continue
    let mut body := #[]
    let mut fork := none
    let mut pc := h.pc
    for r in rest.take 16 do
      if r.slow || r.pc != pc || (!body.isEmpty && cut.contains r.pc) then break
      body := body.push r
      rest := rest.drop 1
      if !r.linear then
        fork := diamond? r (rest.take 12)
        if let some f := fork then rest := rest.drop (f.left.length + f.right.length)
        break
      pc := r.fall
    result := result.push (Superblock.mk h.pc body.toList fork)
  return result

namespace Gate

structure Local where
  xs : Array Wire := regs
  bases : Array SymAddr := regs.map (fun w => if w == zero then .const 0 else .based w 0)
  log : Buffer := []
  pc : Wire := 1
  taken : Wire := zero

def localStep (active : Wire) (s : Local) (r : TextRow) : Build Local := do
  let f := unpack r.ins
  let x := s.xs[f.rs1.val]!
  let y := s.xs[f.rs2.val]!
  let a := s.bases[f.rs1.val]!.addConst f.imm
  let mut log := s.log
  let mut pc ← lit r.fall
  let mut taken := zero
  let mut result := zero
  let mut base := none
  match f.op with
  | .branch b =>
    taken ← branch b x y
    pc ← mux taken (← lit r.target) pc
  | .jal =>
    result := pc
    base := some (SymAddr.const r.fall)
    pc ← lit r.target
  | .lui =>
    result ← lit f.imm
    base := some (SymAddr.const f.imm)
  | .auipc =>
    result ← lit r.target
    base := some (SymAddr.const r.target)
  | .load op =>
    let (v,l) ← reload log op a active
    result := v
    log := l
  | .store w => log ← spill log ⟨a,w,y⟩ active
  | .fence => pure ()
  | _ =>
    let operand ← if f.imm == 0 then pure y else lit f.imm
    result ← alu f.op x operand
    if f.op == .r .add && f.rs2 == 0 then base := some a
  let mut t := {s with pc, taken, log}
  if f.rd != 0 then
    t := {t with
      xs := t.xs.set! f.rd.val result
      bases := t.bases.set! f.rd.val (base.getD (.based result 0))}
  return t

def stretch (active : Wire) (s : Local) (rows : List TextRow) : Build Local := do
  let mut t := s
  for r in rows do t ← localStep active t r
  flush t.log active
  return {t with log := []}

def block (b : Superblock) : Build Unit := do
  start
  same 1 (← lit b.leader)
  same 37 zero
  let s ← stretch en {} b.body
  match b.fork with
  | none => finish s.pc s.xs zero zero zero zero zero
  | some f =>
    -- A disabled lane need not have zero input registers. Gate the
    -- predicate before complementing it relative to the lane enable.
    let takeRight ← band en s.taken
    act fun f => {f with taken := f.atW takeRight == 1}
    let l ← stretch (← inv takeRight) s f.left
    let r ← stretch takeRight s f.right
    let mut xs := regs
    for i in [1:32] do xs := xs.set! i (← mux takeRight r.xs[i]! l.xs[i]!)
    finish (← lit f.joinPc) xs zero zero zero zero zero

end Gate

def Superblock.compile (b : Superblock) : Net := ((Gate.block b).run {}).2

end RvLift.Cfg
