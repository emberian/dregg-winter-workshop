import RvLift.Arx.PlanFile

/-!
# The free words of a plan on a private input, for the prover

A plan's programs have inputs no link names: the words the memory port reads, the quotients of divisions,
and the private input. `freeWords` computes them for one input by running the plan's programs in order over
the port's cells, with the bytes the run writes. Nothing of it is trusted: the key's rows, the memory
argument and the multiplier decide whether the witness it leads to is one.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa
open Dsig.Compiler.Arx (Op Prog)
open Dsig.Compiler.SlabPlan (AVal Inst)

set_option autoImplicit false

/-- An op's value on the registers in an array: `evalOp` (`evalOpA_eq`), each read in constant time. -/
def evalOpA (vs : Array Word) : Op 64 → Word
  | .add i j => vs.getD i 0 + vs.getD j 0
  | .addc i c => vs.getD i 0 + c
  | .lin c ts => ts.foldl (fun acc t => acc ^^^ t.2.eval (vs.getD t.1 0)) c
  | .andx i j k => (vs.getD i 0 &&& vs.getD j 0) ^^^ vs.getD k 0
  | .mul i j => vs.getD i 0 * vs.getD j 0
  | .mulhi i j => Dsig.Compiler.Arx.mulHigh (vs.getD i 0) (vs.getD j 0)
  | .copy i => vs.getD i 0
  | .sub i j => vs.getD i 0 - vs.getD j 0
  | .ltu i j => Dsig.Compiler.Arx.ltWord (vs.getD i 0) (vs.getD j 0)
  | .andc i c => vs.getD i 0 &&& c
  | .sar i k => (vs.getD i 0).sshiftRight k

theorem evalOpA_eq (vs : Array Word) (op : Op 64) : evalOpA vs op = Dsig.Compiler.Arx.evalOp vs.toList op := by
  have h (i : Nat) : vs.getD i 0 = vs.toList.getD i 0 := by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  cases op <;> simp only [evalOpA, Dsig.Compiler.Arx.evalOp, Dsig.Compiler.Arx.linVal, h]

/-- The free words of a plan on one input: every instance's in order, each instance's in input order; and
the bytes the run writes. -/
structure Free where
  words : Array Word
  out : ByteArray

/-- One instance's registers, its free inputs filled in as the program runs: an access reads its cell (the
image's, `Elf.cell`, until an access writes it) as soon as its key is computed and the accesses before it
have written, a quotient is computed when its operands are (`B.quos`). A pinned output word that does not
get its pinned value is an error: the input's run leaves the plan's path. -/
def runInst (e : Elf) (k : Nat) (p : Prog 64) (ops : Array AOp) (acc : Array PA) (quos : Array Quo) (x : Inst (Prog 64 × Nat))
    (vals : AVal → Word) (cells : Std.HashMap Nat Word) : Except String (Array Word × Array Word × Std.HashMap Nat Word) := do
  let mut cells := cells
  let mut vs : Array Word := (x.links.map vals).toArray
  vs := vs ++ Array.replicate (p.inputs - vs.size) (0 : Word)
  let mut j := 0
  let mut read := false
  for t in [0:ops.size + 1] do
    -- the accesses whose words are computed by now
    for _ in [0:2 * acc.size] do
      let some a := acc[j]? | break
      if !read then
        if a.key ≥ vs.size then break
        let key := vs.getD a.key 0
        vs := vs.set! a.rd (cells.getD key.toNat (e.cell key))
        read := true
      else
        if let some w := a.wr then
          if w ≥ vs.size then break
          cells := cells.insert (vs.getD a.key 0).toNat (vs.getD w 0)
        read := false
        j := j + 1
    for u in quos do
      if u.pos == t then
        let val : Sym → Word := fun | .const c => c | .reg r _ => vs.getD r 0 | _ => 0
        let d := val u.den
        vs := vs.set! u.q (if d == 0 then 0 else val u.num / d)
    if let some op := ops[t]? then vs := vs.push (evalOpA vs op)
  if j != acc.size then throw s!"instance {k}: port access {j} has no key or written word"
  let out := p.outputs.toArray.map fun r => vs.getD r 0
  for (q, v) in x.pins do
    if out.getD q 0 != v then throw s!"instance {k}: output {q} is {(out.getD q 0).toHex}, pinned to {v.toHex}: the run on this input does not take the plan's path"
  return (out, vs.extract x.links.length p.inputs, cells)

def freeWords (e : Elf) (plan : List Piece) (input : ByteArray) : Except String Free := do
  let mut A := AState.init e
  let mut cells : Std.HashMap Nat Word := {}
  let mut outs : Array (Array Word) := #[]
  let mut frees : Array Word := #[]
  let mut at_ := 0
  for g in plan do
    let some (A', xs) := g.next e A outs.size | throw s!"the plan does not expand at instance {outs.size}"
    match g with
    | .read m =>
      if at_ + 8 * m > input.size then throw s!"the plan reads {at_ + 8 * m} bytes and the input has {input.size}"
      let ws := (Array.range m).map fun i => BitVec.ofNat 64 (Elf.le input (at_ + 8 * i) 8).toNat
      at_ := at_ + 8 * m
      outs := outs.push ws
      frees := frees ++ ws
    | .seg g =>
      let some L := lift (segCfg e A g) g.pc g.n g.dirs | throw "the plan does not lift"
      let ops := L.prog.ops.toArray
      let nout := L.prog.outputs.length
      for x in xs do
        let val : AVal → Word := fun | .const c => c | .out k q => (outs.getD k #[]).getD q 0
        let (out, free, cells') ← runInst e outs.size L.prog ops L.fin.acc L.fin.b.quos x val cells
        cells := cells'
        -- the port reads after the outputs, as `AVal.out` names them
        outs := outs.push (if nout == out.size then out ++ free else out)
        frees := frees ++ free
    A := A'
  if at_ != input.size then throw s!"the plan reads {at_} bytes and the input has {input.size}"
  let bytes := A.out.map fun v => match v with
    | .const c => c
    | .out k q => (outs.getD k #[]).getD q 0
  return ⟨frees, ⟨(bytes.map fun v => v.toNat.toUInt8).toArray⟩⟩

end RvLift.Arx
