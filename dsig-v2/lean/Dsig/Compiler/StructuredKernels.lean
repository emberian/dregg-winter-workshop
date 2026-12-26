-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.RvsdgRewrite
import Dsig.Compiler.RvsdgLoops

/-! # `Dsig.Compiler.StructuredKernels`: programs compiled through the structured stack

* `sipHash`: SipHash-2-4 of two message words, as `LcnfCode` with its rounds in loops.
* `batch k`: `k` hidden orders `(quantity, limit)` filled at one hidden price when their limit allows it. Gives
  the value of the fills, whether it is within a public cap, and the fee rate of a hidden tier, read from a
  public table.
* `varint`: a little-endian base-128 integer (LEB128) read from the bytes of a hidden word, as `LcnfCode` with a
  loop that stops at the first byte whose top bit is clear. Its circuit is the one of the loop driven along its exits
  (`RvsdgLoops.ofCode`): in a round that runs the power of 128 is a constant, so no product is left. It has 17 words
  and 16 AND rows; the loop as written has 67 words, 54 AND rows and 6 products.
* `lengths`: two such integers from two hidden words, and their sum. The first loop has the second after it and the
  second the sum; both are driven: 33 words and 31 AND rows for 133 words, 107 AND rows and 12 products.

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
  | and (a b : Ref)
  | mul (a b : Ref)
  | shr (a : Ref) (r : Fin 64)

/-- The temporaries an instruction defines; the last is its result. -/
def Ins.lets (n : Nat) : Ins → List (LcnfLetVal Word64)
  | .add a b => [.binOp .add (a.arg n) (b.arg n)]
  | .xor a b => [.prim (WordPrim.bin .xor).code [a.arg n, b.arg n]]
  | .rotl a r => [.prim (WordPrim.shift .lsl r).code [a.arg n],
      .prim (WordPrim.shift .lsr (0 - r)).code [a.arg (n + 1)],
      .prim (WordPrim.bin .or).code [.bvar 1, .bvar 0]]
  | .and a b => [.prim (WordPrim.bin .and).code [a.arg n, b.arg n]]
  | .mul a b => [.binOp .mul (a.arg n) (b.arg n)]
  | .shr a r => [.prim (WordPrim.shift .lsr r).code [a.arg n]]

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

/-! ## A length that is data -/

/-- One round on the bytes left, the value so far and the power of 128 it is at; then whether another byte follows. -/
def varintRound : List Ins × Ref × List Ref :=
  ([.and (.v 0) (.k 127),      -- 0
    .mul (.t 0) (.v 2),        -- 1
    .add (.v 1) (.t 1),        -- 2: the value
    .shr (.v 0) 8,             -- 3: the bytes left
    .mul (.v 2) (.k 128),      -- 4: the power
    .and (.v 0) (.k 128)],     -- 5: another byte follows
   .t 5, [.t 3, .t 2, .t 4])

def varintBody : LcnfThetaBody Word64 :=
  let ls := lets varintRound.1
  ls.foldr .letValue (.yield (varintRound.2.1.arg ls.length) (varintRound.2.2.map (Ref.arg ls.length)))

/-- The integer in the bytes of variable 0: seven bits of each byte, lowest first, up to the first byte whose top bit
is clear, eight bytes at most. -/
def varint : LcnfCode Word64 := .jpLoop [.bvar 0, .const 0#64, .const 1#64] 8 varintBody (.ret (.bvar 1))

/-- Its circuit, the loop driven: the word is hidden and the integer public. -/
def varintCircuit : Option SlabCircuit := RvsdgLoops.ofCode 64 [] [] 1 varint

/-- A witness on `pub` exists exactly when `pub` is the integer of some word. -/
theorem varintCircuit_sat_iff {c : SlabCircuit} (h : varintCircuit = some c) (pub : List Word64) :
    (∃ w, c.Sat pub w) ↔ ∃ vars, vars.length = 1 ∧ pub = RvsdgSlab.pubOf [] vars [(evalLcnf (wordEnv []) vars [] varint).1] :=
  RvsdgLoops.ofCode_sat_iff (limit := 64) (T := []) (pubIn := []) (n := 1) (code := varint) h pub

/-- It has no more rows of any kind than the circuit of the loop as written. -/
theorem varintCircuit_rows_le {a c : SlabCircuit} (ha : RvsdgSlab.ofCode [] [] 1 varint = some a) (h : varintCircuit = some c) :
    c.andRows.length ≤ a.andRows.length ∧ c.mulRows.length ≤ a.mulRows.length ∧ c.shoutReads.length ≤ a.shoutReads.length :=
  by
    obtain ⟨d, hd, le, _⟩ := RvsdgLoops.ofCode_rows_le (limit := 64) ha
    unfold varintCircuit at h
    rw [h] at hd
    cases hd
    exact le

/-- Two integers, each in the bytes of one variable, and their sum. -/
def lengths : LcnfCode Word64 :=
  .jpLoop [.bvar 0, .const 0#64, .const 1#64] 8 varintBody <|
  -- the first loop's three variables, then the two parameters
  .jpLoop [.bvar 4, .const 0#64, .const 1#64] 8 varintBody <|
  .letValue (.binOp .add (.bvar 1) (.bvar 4)) (.ret (.bvar 0))

/-- Its circuit, both loops driven: the words are hidden and the sum public. -/
def lengthsCircuit : Option SlabCircuit := RvsdgLoops.ofCode 64 [] [] 2 lengths

theorem lengthsCircuit_sat_iff {c : SlabCircuit} (h : lengthsCircuit = some c) (pub : List Word64) :
    (∃ w, c.Sat pub w) ↔ ∃ vars, vars.length = 2 ∧ pub = RvsdgSlab.pubOf [] vars [(evalLcnf (wordEnv []) vars [] lengths).1] :=
  RvsdgLoops.ofCode_sat_iff (limit := 64) (T := []) (pubIn := []) (n := 2) (code := lengths) h pub

theorem lengthsCircuit_rows_le {a c : SlabCircuit} (ha : RvsdgSlab.ofCode [] [] 2 lengths = some a) (h : lengthsCircuit = some c) :
    c.andRows.length ≤ a.andRows.length ∧ c.mulRows.length ≤ a.mulRows.length ∧ c.shoutReads.length ≤ a.shoutReads.length :=
  by
    obtain ⟨d, hd, le, _⟩ := RvsdgLoops.ofCode_rows_le (limit := 64) ha
    unfold lengthsCircuit at h
    rw [h] at hd
    cases hd
    exact le

#assert_std_axioms varintCircuit_sat_iff varintCircuit_rows_le lengthsCircuit_sat_iff lengthsCircuit_rows_le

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
  artifact "structured_batch8" 18 (batchCircuit (RvsdgRewrite.simplify (wordEnv [feeRates]))) ++
  artifact "structured_varint8" 1 varintCircuit ++
  artifact "structured_lengths8" 2 lengthsCircuit

-- The reference vector: key `00 … 0f`, message `00 … 0e`.
#guard (evalLcnf (wordEnv []) [0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x0706050403020100, 0x0f0e0d0c0b0a0908] [] sipHash).1 ==
  0xa129ca6149be45e5#64

/-- AND rows, multiplications, reads. -/
def size (c? : Option SlabCircuit) : Option (Nat × Nat × Nat) :=
  c?.map fun c => (c.andRows.length, c.mulRows.length, c.shoutReads.length)

-- 0xE5 0x8E 0x26 is 624485, and what follows the last byte is not read; eight bytes give 56 bits
#guard (evalLcnf (wordEnv []) [0xAA268EE5#64] [] varint).1 == 624485#64
#guard (evalLcnf (wordEnv []) [BitVec.allOnes 64] [] varint).1 == BitVec.ofNat 64 (2 ^ 56 - 1)
#guard (artifact "structured_varint8" 1 varintCircuit).length = 2
-- the loop as written, and driven
#guard size (RvsdgSlab.ofCode [] [] 1 varint) = some (54, 6, 0)
#guard size varintCircuit = some (16, 0, 0)
#guard size (RvsdgLoops.drivenCode 64 [] [] 1 varint) = some (16, 0, 0)
#guard ((RvsdgSlab.ofCode [] [] 1 varint).map (·.numWords), varintCircuit.map (·.numWords)) = (some 67, some 17)
-- two of them and their sum: a loop with code after it is driven too
#guard (evalLcnf (wordEnv []) [0xAA268EE5#64, 0x7f#64] [] lengths).1 == 624612#64
#guard (artifact "structured_lengths8" 2 lengthsCircuit).length = 2
#guard size (RvsdgSlab.ofCode [] [] 2 lengths) = some (107, 12, 0)
#guard size lengthsCircuit = some (31, 0, 0)
#guard size (RvsdgLoops.drivenCode 64 [] [] 2 lengths) = some (31, 0, 0)
#guard ((RvsdgSlab.ofCode [] [] 2 lengths).map (·.numWords), lengthsCircuit.map (·.numWords)) = (some 133, some 33)

end Dsig.Compiler.StructuredKernels
