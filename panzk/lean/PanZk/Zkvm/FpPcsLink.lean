import PanZk.Zkvm.SemVmRegionsEmit

/-! Relocate the bound opening verifier as an ordinary SemVM subprogram.
Word ids need a map because we insert pointer arithmetic. Field ids do not
change. The appended carry is an even arena cell base. Every address in the
opening keeps its local meaning, including the dynamic outputs of allocators.

This transform is for the generated opening books, whose call destinations
are fixed and whose template table is consumed by one chain per shape.
It supplies address translation only. The caller binds the independently
derived opening digest and chooses the registered program for each shape. -/

namespace PanZk.Zkvm.FpPcsLink

open PanZk.Zkvm.SemVmRegionsEmit

set_option autoImplicit false

/-- Purely structural binary trie over `Nat` (avoids `Std.HashMap`/`Std.HashSet` array and hashing
overhead when reduced inside Lean's kernel via `decide +kernel`). -/
inductive NatMap (α : Type) where
  | empty
  | node (val : Option α) (l r : NatMap α)

def NatMap.get {α : Type} : NatMap α → Nat → Option α
  | .empty, _ => none
  | .node v _ _, 0 => v
  | .node _ l r, i + 1 =>
    match i % 2 with
    | 0 => l.get (i / 2)
    | _ => r.get (i / 2)

def NatMap.singleton {α : Type} : Nat → Nat → α → NatMap α
  | 0, _, _ => .empty
  | _ + 1, 0, x => .node (some x) .empty .empty
  | fuel + 1, i + 1, x =>
    match i % 2 with
    | 0 => .node none (NatMap.singleton fuel (i / 2) x) .empty
    | _ => .node none .empty (NatMap.singleton fuel (i / 2) x)

def NatMap.insert {α : Type} : NatMap α → Nat → α → NatMap α
  | .empty, k, x => NatMap.singleton (k + 1) k x
  | .node _ l r, 0, x => .node (some x) l r
  | .node v l r, i + 1, x =>
    match i % 2 with
    | 0 => .node v (l.insert (i / 2) x) r
    | _ => .node v l (r.insert (i / 2) x)

def NatMap.contains {α : Type} (m : NatMap α) (k : Nat) : Bool := (m.get k).isSome

instance {α : Type} : EmptyCollection (NatMap α) := ⟨.empty⟩
instance {α : Type} : GetElem? (NatMap α) Nat α (fun m k => (m.get k).isSome = true) where
  getElem m k h := (m.get k).get h
  getElem? m k := m.get k

/-- Relocating the left operand commutes with address arithmetic,
including across 64-bit wraparound. -/
theorem relocateAdd (base x k : BitVec 64) : base + (x + k) = (base + x) + k := by
  simp [BitVec.add_assoc]
theorem relocateSub (base x k : BitVec 64) : base + (x - k) = (base + x) - k := by
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- Local word operands and the optional address operand. A relocated
sum needs only its left input in absolute coordinates. All guards, call
arguments, return values and carries stay local. Field ids are separate. -/
def uses (op : SOp) (moveBase : Bool) : List Nat × Option Nat :=
  match op with
  | .consRead c p | .hashRead c p => ([c], some p)
  | .add a b | .sub a b => if moveBase then ([b], some a) else ([a,b], none)
  | .const _ | .extLin .. | .extMul .. | .extToWords .. => ([], none)
  | .xor a b | .and a b | .or a b | .mul a b | .ltu a b => ([a,b], none)
  | .not a | .shift a _ | .isZero a | .neZero a | .bit0 a | .trap a | .peek a .. =>
    ([a], none)
  | .mux c a b | .consAlloc c a b => ([c,a,b], none)
  | .hashAlloc c a b d e => ([c,a,b,d,e], none)
  | .hash c ws => (c :: ws, none)
  | .hashAl ws _ | .extFromWords ws | .block _ ws => (ws, none)
  | .call c dst a b carry _ => (c :: dst :: a :: b :: carry, none)
  | .callRow0 c _ a b carry | .look c _ _ a b carry => (c :: a :: b :: carry, none)
  | .tread c key .. => ([c,key], none)
  | .twistRd _ _ c a => ([c,a], none)
  | .twistWr _ v => ([v], none)
  | .reserve _ => ([], none)

/-- Uses follow their definitions. Walking backwards, each definition
therefore sees all consumers, including mixed address and ordinary uses. -/
def addressOnly (src : SemSrc) : NatMap Unit :=
  let i0 := src.ops.foldl (fun n op => n + op.outs) (2 + src.ncarry)
  let init : Nat × NatMap Unit × NatMap Unit × NatMap Unit :=
    (i0, ({} : NatMap Unit).insert src.ret (), {}, {})
  let res := src.ops.reverse.foldl (fun (i, ordinary, addresses, moved) op =>
    let i := i - op.outs
    let candidate := match op with
      | .add .. | .sub .. => addresses.contains i && !ordinary.contains i
      | _ => false
    let moved := if candidate then moved.insert i () else moved
    let (words, cell) := uses op candidate
    let ordinary := words.foldl (fun m w => m.insert w ()) ordinary
    let addresses := match cell with | some p => addresses.insert p () | none => addresses
    (i, ordinary, addresses, moved)) init
  res.2.2.2

/-- How far a region's memory-access cells move: the appended carry takes the first free word,
so every cell moves up by the largest block size, a multiple of each port's (block sizes are
`4 * slots`, powers of two), which keeps every block aligned. `0` without memory accesses. -/
def twistShift (src : SemSrc) : Nat :=
  let cells := src.ops.filterMap fun op => match op with
    | .twistRd p _ _ _ => some p
    | _ => none
  cells.foldl (fun m p => max m (4 * (cells.filter (· == p)).length)) 0

def remap (op : SOp) (ids : NatMap Nat) (offset base tw : Nat) (addresses : NatMap Nat) : SP Nat := do
  let w := fun (i : Nat) => (ids.get i).getD 0
  let addrOf := fun (i : Nat) => (addresses.get i).getD 0
  let reloc := fun id => SP.addK (w id) (BitVec.ofNat 64 offset)
  let relative := fun en ptr => do
    SP.mux (w en) (← SP.sub ptr base) (← SP.const 0#64)
  match op with
  | .const k => SP.const k
  | .xor a b => SP.xor (w a) (w b)
  | .not a => SP.not (w a)
  | .and a b => SP.and (w a) (w b)
  | .or a b => SP.or (w a) (w b)
  | .shift a s => SP.shift (w a) s
  | .add a b => SP.add (w a) (w b)
  | .sub a b => SP.sub (w a) (w b)
  | .mul a b => SP.emit (.mul (w a) (w b))
  | .ltu a b => SP.ltu (w a) (w b)
  | .isZero a => SP.isZero (w a)
  | .neZero a => SP.neZero (w a)
  | .bit0 a => SP.bit0 (w a)
  | .mux m t f => SP.mux (w m) (w t) (w f)
  | .trap c => SP.emit (.trap (w c))
  | .consRead c p => SP.emit (.consRead (w c) (addrOf p))
  | .hashRead c p => SP.emit (.hashRead (w c) (addrOf p))
  | .consAlloc c f s => relative c (← SP.consAlloc (w c) (w f) (w s))
  | .hashAlloc c a b d e => relative c (← SP.hashAlloc (w c) (w a) (w b) (w d) (w e))
  | .hash c xs => SP.emit (.hash (w c) (xs.map w))
  | .call c dst a b carry adj =>
    SP.emit (.call (w c) (← reloc dst) (w a) (w b) (carry.map w ++ [base]) adj)
  | .callRow0 c src a b carry =>
    SP.callRow0 (w c) (src + offset) (w a) (w b) (carry.map w ++ [base])
  | .hashAl xs n => SP.hashAl (xs.map w) n
  | .look c src pos a b carry =>
    SP.emit (.look (w c) (src + offset) pos (w a) (w b) (carry.map w ++ [base]))
  | .peek c src pos n => SP.emit (.peek (w c) (src + offset) pos (n+1))
  | .tread c key tbl pos n => SP.emit (.tread (w c) (w key) tbl pos n)
  | .extLin c ts => SP.extLinC c ts
  | .extMul a b => SP.extMul a b
  | .extFromWords ws => SP.extFromWords (ws.map w)
  | .extToWords a => SP.emit (.extToWords a)
  | .block circuit xs => SP.emit (.block circuit (xs.map w))
  | .twistRd p cell c a => SP.emit (.twistRd p (cell + tw) (w c) (w a))
  | .twistWr cell v => SP.emit (.twistWr (cell + tw) (w v))
  | .reserve n => SP.emit (.reserve (if tw = 0 then n else n + tw - 1))

def initIds : Nat → NatMap Nat
  | 0 => .empty
  | n + 1 => (initIds n).insert n n

def pushOuts (ids : NatMap Nat) (i out : Nat) : Nat → NatMap Nat
  | 0 => ids
  | k + 1 => (pushOuts ids i out k).insert (i + k) (out + k)

def regionOps (offset base tw : Nat) (moved : NatMap Unit) :
    List SOp → Nat → NatMap Nat → NatMap Nat → SP (NatMap Nat)
  | [], _, ids, _ => pure ids
  | op :: ops, i, ids, addresses => do
    let moveBase := op.outs == 1 && moved.contains i
    let addresses ← match (uses op moveBase).2 with
      | some p =>
        if addresses.contains p then pure addresses
        else do
          let absolute ← SP.add base ((ids.get p).getD 0)
          pure (addresses.insert p absolute)
      | none => pure addresses
    let out ← match op with
      | .add a b => SP.add (if moveBase then (addresses.get a).getD 0 else (ids.get a).getD 0) ((ids.get b).getD 0)
      | .sub a b => SP.sub (if moveBase then (addresses.get a).getD 0 else (ids.get a).getD 0) ((ids.get b).getD 0)
      | _ => remap op ids offset base tw addresses
    let addresses := if moveBase then addresses.insert i out else addresses
    let ids := pushOuts ids i out op.outs
    regionOps offset base tw moved ops (i + op.outs) ids addresses

def regionProg (offset : Nat) (src : SemSrc) : SP Nat := do
  let base ← SP.carryIn src.ncarry
  let moved := addressOnly src
  let tw := twistShift src
  let ids ← regionOps offset base tw moved src.ops (2 + src.ncarry) (initIds (2 + src.ncarry)) {}
  return (ids.get src.ret).getD 0

/-- Same `regionId`, `name`, `cost`, `ops`, `ret`, `ncarry` as `region`, without computing `slotBase` via `SemReg.runX`. -/
def regionRaw (offset : Nat) (src : SemSrc) : SemSrc :=
  let r := (regionProg offset src).run { nvals := 2 + (src.ncarry + 1), nexts := 0, ops := [] }
  { regionId := offset + src.regionId, name := s!"pcs{offset}_{src.name}", cost := src.cost,
    ops := r.2.ops.reverse, ret := r.1, slotBase := 0, ncarry := src.ncarry + 1 }

private theorem addressOnly_congr {s t : SemSrc} (hnc : s.ncarry = t.ncarry) (hops : s.ops = t.ops) (hret : s.ret = t.ret) :
    addressOnly s = addressOnly t := by
  unfold addressOnly; rw [hnc, hops, hret]

private theorem twistShift_congr {s t : SemSrc} (hops : s.ops = t.ops) :
    twistShift s = twistShift t := by
  unfold twistShift; rw [hops]

theorem regionProg_congr {offset : Nat} {s t : SemSrc} (hnc : s.ncarry = t.ncarry) (hops : s.ops = t.ops) (hret : s.ret = t.ret) :
    regionProg offset s = regionProg offset t := by
  unfold regionProg
  rw [hnc, hops, hret, addressOnly_congr hnc hops hret, twistShift_congr hops]

/-- Recompute the slot layout after inserting the new operations. -/
def region (offset : Nat) (src : SemSrc) : SemSrc :=
  SP.regionC (offset + src.regionId) s!"pcs{offset}_{src.name}" src.cost (src.ncarry + 1) (regionProg offset src)

-- Three reads, one conversion of the original pointer. The bases
-- of the +1 and -1 expressions are used exclusively as addresses.
private def stride : SemSrc :=
  { regionId := 0, name := "stride", cost := 1, slotBase := 0, ret := 9,
    ops := [.const 1#64, .consRead 2 0, .add 0 2, .consRead 2 5, .sub 5 2, .hashRead 2 8] }

#guard (region 1 stride).ops ==
  [.const 1#64, .add 2 0, .consRead 3 4, .add 4 3, .consRead 3 7, .sub 7 3, .hashRead 3 10]
#guard (region 1 stride).ret == 11

-- Returning the second address requires its local value. Both reads
-- reuse the same converted cell. A trap appends no SSA word.
private def mixed : SemSrc :=
  { stride with
    ret := 3
    ops := [.const 1#64, .trap 1, .add 0 2, .consRead 2 3, .hashRead 2 3] }

#guard (region 1 mixed).ops ==
  [.const 1#64, .trap 1, .add 0 3, .add 2 4, .consRead 3 5, .hashRead 3 5]
#guard (region 1 mixed).ret == 4

def relocate (offset : Nat) (book : SemBook) : List SemSrc :=
  book.srcs.map (region offset)

abbrev Digest := Nat × Nat × Nat × Nat

private def checkDigest (en ptr : Nat) (expected : Digest) : SP Unit := do
  let (a,b,c,d) ← SP.hashRead en ptr
  let (e,f,g,h) := expected
  let lo ← SP.or (← SP.xor a e) (← SP.xor b f)
  let hi ← SP.or (← SP.xor c g) (← SP.xor d h)
  SP.trapIf (← SP.and (← SP.bit0 en) (← SP.neZero (← SP.or lo hi)))

/-- Call the relocated opening on the subarena at base, binding all four
digest words. Return the absolute pointer to the verified digest. -/
def check (offset en base : Nat) (expected : Digest) : SP Nat := do
  let z ← SP.const 0#64
  let invalid ← SP.or (← SP.bit0 base) (← SP.neZero (← SP.shr base 32))
  SP.trapIf (← SP.and (← SP.bit0 en) invalid)
  let localPtr ← SP.callC en (← SP.const (BitVec.ofNat 64 offset)) z z [base]
  let ptr ← SP.add base localPtr
  checkDigest en ptr expected
  SP.mux en ptr z

/-- Join the caller's ordinary opening digest (aligned state, root,
point and value) and expected bank-aware digest to the same execution.
stmtCell is the fixed, even local cell computed by SemVmQueryPhase. -/
def checkBound (offset stmtCell en base : Nat) (ordinary bank : Digest) : SP Nat := do
  let result ← check offset en base bank
  checkDigest en (← SP.addK base (BitVec.ofNat 64 stmtCell)) ordinary
  return result

/-- A small caller used to exercise a nonzero address and region offset
in the ordinary Rust SemVM interpreter and proof system. The complete
statement exposes the returned hash, independently checked in the harness. -/
def linked (opening : SemBook) (stmtCell : Nat) : SemBook :=
  let entry := SP.region 0 "pcs_caller" 1 do
    let one ← SP.const 1#64
    let z ← SP.const 0#64
    let (base, _) ← SP.consRead one z
    let bank ← SP.hashRead one (← SP.const 2#64)
    let ordinary ← SP.hashRead one (← SP.const 4#64)
    checkBound 1 stmtCell one base ordinary bank
  { opening with name := "linked_uniform_child_opening", srcs := entry :: relocate 1 opening }

end PanZk.Zkvm.FpPcsLink
