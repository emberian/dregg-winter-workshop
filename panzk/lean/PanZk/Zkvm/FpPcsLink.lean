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

private def remap (op : SOp) (ids : Array Nat) (offset base : Nat) : SP Nat := do
  let w := fun (i : Nat) => ids[i]!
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
  | .consRead c p => SP.emit (.consRead (w c) (← SP.add base (w p)))
  | .hashRead c p => SP.emit (.hashRead (w c) (← SP.add base (w p)))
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

/-- Recompute the slot layout after inserting the new operations. -/
def region (offset : Nat) (src : SemSrc) : SemSrc :=
    SP.regionC (offset + src.regionId) s!"pcs{offset}_{src.name}" src.cost (src.ncarry + 1) do
  let base ← SP.carryIn src.ncarry
  let mut ids := (List.range (2 + src.ncarry)).toArray
  for op in src.ops do
    let out ← remap op ids offset base
    for j in List.range op.outs do
      ids := ids.push (out + j)
  return ids[src.ret]!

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
