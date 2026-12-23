-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.RvsdgRewrite

/-! # `Dsig.Compiler.StructuredKernels`: programs compiled through the structured stack

* `sipHash`: SipHash-2-4 of two message words, as `LcnfCode` with its rounds in loops.
* `batch k`: `k` hidden orders `(quantity, limit)` filled at one hidden price when their limit allows it. Gives
  the value of the fills, whether it is within a public cap, and the fee rate of a hidden tier, read from a
  public table.

`artifacts` are their circuits (`SLBC`) with the order in which a prover computes the words (`SLRN`);
`crates/dsig-slab/tests/structured_kernels.rs` proves them. -/

namespace Dsig.Compiler.StructuredKernels

open Dsig.Compiler Dsig.Compiler.WRegion Dsig.Compiler.WordRvsdg Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-! ## Code with named temporaries -/

/-- A variable of the enclosing scope, a temporary, or a constant. -/
inductive Ref where
  | v (i : Nat)
  | t (j : Nat)
  | k (c : Word64)

/-- `r` where `n` temporaries are in scope. -/
def Ref.arg (n : Nat) : Ref → LcnfArg Word64
  | .v i => .bvar (n + i)
  | .t j => .bvar (n - 1 - j)
  | .k c => .const c

inductive Ins where
  | add (a b : Ref)
  | xor (a b : Ref)
  | rotl (a : Ref) (r : Fin 64)

/-- The temporaries an instruction defines; the last is its result. -/
def Ins.lets (n : Nat) : Ins → List (LcnfLetVal Word64)
  | .add a b => [.binOp .add (a.arg n) (b.arg n)]
  | .xor a b => [.prim (WordPrim.bin .xor).code [a.arg n, b.arg n]]
  | .rotl a r => [.prim (WordPrim.shift .lsl r).code [a.arg n],
      .prim (WordPrim.shift .lsr (0 - r)).code [a.arg (n + 1)],
      .prim (WordPrim.bin .or).code [.bvar 1, .bvar 0]]

/-! ## SipHash-2-4 -/

/-- One round on `v0 … v3`, temporaries numbered as `Ins.lets` makes them: a rotation makes three. -/
def sipRound : List Ins × List Ref :=
  ([.add (.v 0) (.v 1),        -- 0: v0
    .rotl (.v 1) 13,           -- 3
    .xor (.t 3) (.t 0),        -- 4: v1
    .rotl (.t 0) 32,           -- 7: v0
    .add (.v 2) (.v 3),        -- 8: v2
    .rotl (.v 3) 16,           -- 11
    .xor (.t 11) (.t 8),       -- 12: v3
    .add (.t 7) (.t 12),       -- 13: v0
    .rotl (.t 12) 21,          -- 16
    .xor (.t 16) (.t 13),      -- 17: v3
    .add (.t 8) (.t 4),        -- 18: v2
    .rotl (.t 4) 17,           -- 21
    .xor (.t 21) (.t 18),      -- 22: v1
    .rotl (.t 18) 32],         -- 25: v2
   [.t 13, .t 22, .t 25, .t 17])

def lets (is : List Ins) : List (LcnfLetVal Word64) :=
  is.foldl (fun acc i => acc ++ i.lets acc.length) []

def roundBody : LcnfThetaBody Word64 :=
  let ls := lets sipRound.1
  ls.foldr .letValue (.yield (.const 1#64) (sipRound.2.map (Ref.arg ls.length)))

/-- `n` rounds from `init`, whose results are then variables 0 to 3. -/
def rounds (n : Nat) (init : List (LcnfArg Word64)) (body : LcnfCode Word64) : LcnfCode Word64 :=
  .jpLoop init n roundBody body

def block (is : List Ins) (k : Nat → LcnfCode Word64) : LcnfCode Word64 :=
  let ls := lets is
  ls.foldr .letValue (k ls.length)

/-- SipHash-2-4 on variables `k0 k1 m0 m1`. -/
def sipHash : LcnfCode Word64 :=
  block [.xor (.v 0) (.k 0x736f6d6570736575), .xor (.v 1) (.k 0x646f72616e646f6d), .xor (.v 0) (.k 0x6c7967656e657261),
      .xor (.v 1) (.k 0x7465646279746573), .xor (.t 3) (.v 2)] fun n =>
    rounds 2 ([.t 0, .t 1, .t 2, .t 4].map (Ref.arg n)) <|
  -- the loop's four variables, then the five temporaries, then the parameters
  block [.xor (.v 0) (.v 11), .xor (.v 3) (.v 12)] fun n =>
    rounds 2 ([.t 0, .v 1, .v 2, .t 1].map (Ref.arg n)) <|
  block [.xor (.v 0) (.v 18), .xor (.v 2) (.k 0xff)] fun n =>
    rounds 4 ([.t 0, .v 1, .t 1, .v 3].map (Ref.arg n)) <|
  block [.xor (.v 0) (.v 1), .xor (.t 0) (.v 2), .xor (.t 1) (.v 3)] fun n => .ret (Ref.arg n (.t 2))

/-! ## A batch at one price -/

def prim (p : WordPrim) (as : List (PortRef Word64)) : RvsdgNode Word64 := .simple (.coprocCall p.code as)

/-- Inputs: the cap, the price, the tier, then the orders. Outputs: value, within the cap, fee rate. -/
def batch (k : Nat) : RvsdgRegion Word64 :=
  let arm (o : PortRef Word64) : RvsdgRegion Word64 := .mk 1 none [] [o] none
  let order (i : Nat) : List (RvsdgNode Word64) :=
    let b := 4 * i
    [prim (.cmp .uge) [.input (2 * i + 4), .input 1],
     .gamma (.node b) [.input (2 * i + 3)] none [arm (.const 0#64), arm (.input 0)],
     .simple (.mul (.node (b + 1)) (.input 1)),
     .simple (.add (if i = 0 then .const 0#64 else .node (b - 1)) (.node (b + 2)))]
  let value := PortRef.node (4 * k - 1)
  .mk (2 * k + 3) none ((List.range k).flatMap order ++ [prim (.cmp .ule) [value, .input 0], .simple (.lutQuery 0 (.input 2))])
    [value, .node (4 * k), .node (4 * k + 1)] none

def feeRates : List Word64 := [30, 25, 20, 12, 5]

def batchCap : Word64 := 1000000

/-- The batch of eight with the public cap fixed. -/
def batchCircuit (opt : RvsdgRegion Word64 → RvsdgRegion Word64 × EqSatCert Word64) : Option SlabCircuit :=
  RvsdgSlab.ofPolicy [feeRates] [] (batch 8) [batchCap] opt

/-! ## Artifacts -/

/-- A circuit whose inputs are its first `n` words, with its run order if the checker accepts one. -/
def artifact (name : String) (n : Nat) (c? : Option SlabCircuit) : List (String × ByteArray) :=
  match c? with
  | none => []
  | some c =>
    let C : SlabCall.Circuit := ⟨c, []⟩
    let ins := List.range n
    let order := C.schedule ins
    if C.runOkFast (fun _ => none) ins order then
      [(name ++ ".slbc", encodeSlabCircuitSlbc c), (name ++ ".slrn", SlabCall.encodeRun C (ins.map fun i => (i, i)) order)]
    else []

def artifacts : List (String × ByteArray) :=
  artifact "structured_siphash24" 4 (RvsdgSlab.ofCode [] [2, 3] 4 sipHash) ++
  artifact "structured_batch8" 18 (batchCircuit (RvsdgRewrite.simplify (wordEnv [feeRates])))

-- The reference vector: key `00 … 0f`, message `00 … 0e`.
#guard (evalLcnf (wordEnv []) [0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x0706050403020100, 0x0f0e0d0c0b0a0908] [] sipHash).1 ==
  0xa129ca6149be45e5#64

/-- AND rows, multiplications, reads. -/
def size (c? : Option SlabCircuit) : Option (Nat × Nat × Nat) :=
  c?.map fun c => (c.andRows.length, c.mulRows.length, c.shoutReads.length)

end Dsig.Compiler.StructuredKernels
