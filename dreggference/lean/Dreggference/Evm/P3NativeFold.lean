-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3Wide

/-!
Fold each WHIR suffix tree (three for S03, two for ExitP) and materialize the selector
coordinates in query order. Input is the little-endian Poly192 draws,
the big-endian 32-bit indices and the three sets of rows at the selected profile's widths.
Return all packed folds in tree order, then all packed Cantor coordinates
in the same order (high variable first within each query). Authentication
and transcript replay belong to the enclosing decision.
-/
namespace Dreggference.Evm.P3NativeFold
set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def c := pushNat
private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))
private def dup (n : Nat) := op (0x7f+n)
private def swap (n : Nat) := op (0x8f+n)
private def pop := op 0x50
private def g (i : Nat) := eMload (c i)
private def put (i : Nat) := mstore (c i)
private def add (a : EvmStmt) (i : Nat) := eAdd a (c i)
private def inc (a n : Nat) := put a (add (g a) n)
private def check (a : EvmStmt) := unlessDo a (seqList [c 0,c 0,.halt .revertOp])

-- P3Wide owns 0..0x3ff and a 64 KiB conversion table. Temp arrays
-- hold three cubic accumulators per query, up to 43 queries.
private def src := 0x400
private def dst := 0x420
private def idx := 0x440
private def tmp := 0x460
private def coin := 0x480
private def base := 0x4a0
private def step := 0x4c0
private def stop := 0x4e0
private def wt := 0x500
private def prep := 0x700
-- ExitP's 32-column base rows need 32 weight words from `wt`, so its
-- caches and accumulators sit higher (`big`).
private def prepAt (big : Bool) := if big then 0xd00 else prep
private def accum := 0xa00
private def out := 0x1c00
private def accumAt (big : Bool) := if big then 0x1000 else accum
private def outAt (big : Bool) := if big then 0x2200 else out
private def table := 0xa000

#guard accum + 96*43 ≤ out
#guard out + 32*(14*43 + 10*31 + 6*22) ≤ table
#guard wt + 32*32 ≤ prepAt true ∧ prepAt true + 3*192 ≤ accumAt true
#guard accumAt true + 96*23 ≤ outAt true
#guard outAt true + 32*((23 + 17) + (10*23 + 6*17)) ≤ table

-- The first weight variable controls adjacent symbols. The remaining
-- variables double the tensor in place, matching adjacent-pair interpolation.
private def weights : EvmFn :=
  { name := "_weights"
    body := seqList [
      put wt (c 1), put step (c 32),
      whileDo (eLt (g step) (g stop)) (seqList [
        put coin (P3Wide.readF table (g src)), inc src 24,
        put dst (c wt),
        whileDo (eLt (g dst) (add (g step) wt)) (seqList [
          put tmp (P3Wide.times (eMload (g dst)) (g coin)),
          mstore (eAdd (g dst) (g step)) (g tmp),
          mstore (g dst) (eXor (eMload (g dst)) (g tmp)), inc dst 32]),
        put step (eAdd (g step) (g step))])] }

-- For each column, cache all scalar multipliers of the three cubic
-- planes of its weight. The row set shares 9 words for base-field
-- symbols or 18 when the symbols also have three cubic coefficients.
private def prepare (big small : Bool) : EvmStmt :=
  seqList ((List.range 3).flatMap fun side =>
    let p := prepAt big+192*side
    let x := eMload (g base)
    let y := eShr x (c 1)
    let z := if side == 0 then x else if side == 1 then y else eXor x y
    ((List.range 3).map fun i => put (p+32*i) (P3Wide.limb z (2*i))) ++
      (if small then [] else
       [put (p+96) (eXor (g p) (g (p+32))), put (p+128) (eXor (g p) (g (p+64))),
        put (p+160) (eXor (g (p+32)) (g (p+64)))]))

-- The top word is the current plane, in positions 0, 2 and 4 of
-- each byte. Work over GF32[X]/(X^3+X+1) with six MULMODs using
-- diagonals d_i and pair products q_ij. Output coefficients are
-- d0+d1+d2+q12, d0+q12+q01, d0+d1+q02. Mask only at the end.
private abbrev Expr := Nat → EvmStmt
private def reg (i : Nat) : Expr := fun h => dup (h-i)
private def plus (a b : Expr) : Expr := fun h => eXor (a (h+1)) (b h)
private def term (p i : Nat) (a : Expr) : Expr := fun h =>
  eMulMod (a (h+2)) (g (p+32*i)) (reg 2 h)
private def parity (i : Nat) (a : Expr) : Expr := fun h =>
  let v := eAnd (a (h+1)) (reg 1 h)
  if i == 0 then v else eShl v (c i)
private def cubic (p : Nat) : EvmStmt :=
  let cross := fun (i j k : Nat) => term p k (plus (reg (3+i)) (reg (3+j)))
  seqList ([c P3Wide.mask,c P3Wide.modulus,
    dup 3,dup 3,op 0x16,
    dup 4,c 2,op 0x1c,dup 4,op 0x16,
    dup 5,c 4,op 0x1c,dup 5,op 0x16,
    term p 0 (reg 3) 6,term p 1 (reg 4) 7,term p 2 (reg 5) 8,
    cross 0 1 3 9,cross 0 2 4 10,cross 1 2 5 11] ++ P3Wide.reduceCubic 11 ++ [swap 7] ++ List.replicate 7 pop)

private def scalar (p : Nat) : EvmStmt :=
  let a := reg 3
  let result := plus (parity 0 (term p 0 a))
    (plus (parity 2 (term p 1 a)) (parity 4 (term p 2 a)))
  seqList ([c P3Wide.mask,c P3Wide.modulus,dup 3,dup 3,op 0x16,
    result 4,swap 4] ++ List.replicate 4 pop)

-- Read one symbol and accumulate products on the low, high and mixed
-- planes. The quadratic reduction below is linear in the products,
-- so it can be performed just once per row.
private def product (big small : Bool) : EvmStmt :=
  let part := fun i =>
    let a := if i == 0 then dup 2 else add (dup (i+3)) (32*i)
    seqList [if small then scalar (prepAt big+192*i) else cubic (prepAt big+192*i),
      a,swap 1,dup 2,op 0x51,op 0x18,swap 1,op 0x52]
  -- Interpolation weights sum to one. Use the last symbol as the
  -- constant term and multiply only the differences. XOR on the wire
  -- commutes with binary-linear basis conversion.
  let diff := seqList [dup 2, dup 5, op 1, op 0x35, dup 3, op 0x35, op 0x18]
  seqList [if small then P3Wide.unpackK table diff else P3Wide.unpackF table diff,
    dup 1,c 1,op 0x1c,dup 1,dup 3,op 0x18,part 2,part 1,part 0]

-- For T² = T + coeff, low = ac, high = bd, mix = (a+b)(c+d).
-- The product (a+bT)(c+dT) is low + coeff*high + (low+mix)T.
private def combine : EvmStmt :=
  let low := eMload (g dst)
  let high := eMload (add (g dst) 32)
  let mix := eMload (add (g dst) 64)
  eXor (eXor low (P3Wide.byCoeff high)) (eShl (eXor low mix) (c 1))

private def group (big small : Bool) (columns : Nat) : EvmFn :=
  let accum := accumAt big
  let stride := if small then 8 else 24
  { name := if small then "_baseRows" else "_extensionRows"
    body := seqList [
      -- Reading past the frame clears the accumulators for this tree.
      calldataCopy (c accum) eCalldataSize (eSub (g stop) (c accum)),
      put base (c wt), put coin (add (g idx) ((columns-1)*stride)),
      whileDo (eLt (g base) (c (wt+32*(columns-1)))) (seqList [
        -- Carry [distance to last symbol, stop, source, destination] through the hot inner loop.
        prepare big small, eSub (g coin) (g idx), g stop, g idx, c accum,
        whileDo (eLt (dup 2) (dup 3)) (seqList [
          product big small, c 96, op 1, swap 1, c (columns*stride), op 1, swap 1]),
        pop, pop, pop, pop,
        inc base 32, inc idx stride]),
      put dst (c accum),
      whileDo (eLt (g dst) (g stop)) (seqList [
        mstore (g tmp) (eXor combine
          (if small then P3Wide.readK table (g idx) else P3Wide.readF table (g idx))),
        inc idx (columns*stride), inc tmp 32, inc dst 96])] }

private def process (big : Bool) (count offset start output columns : Nat) (small : Bool) : EvmStmt := seqList [
  put src (c (offset*24)), put stop (c (32*columns)), .callFn P3Wide.fns.size,
  put idx (c start), put tmp (c output), put stop (c (accumAt big+96*count)),
  .callFn (P3Wide.fns.size + if small then 1 else 2)]

-- Plonky3 Cantor vectors in the wire polynomial basis, as derived by
-- Plonky3 0d80373 from the six tower generators. Only the first
-- 13 + rate vectors occur. W_j(domain(i)) = domain(i >> j), since
-- x²+x sends each vector to its predecessor (and sends 1 to zero).
private def cantor : Array Nat := #[
  1,0x19c9369f278adc03,0xb848d14948d52b97,0xe5f0921e86ad769e,
  0x454a70e754ee7a57,0xaf1869279f21569f,0x501d2518e3ce5a54,
  0x189be8f8f84c1b84,0x12f4ab0a52ba0969,0x07732d7d6990c817,
  0x06ec364d0a087b2c,0x0671f0101819757d,0x1e3cc5732db6a35f,
  0xa30ac69959393f9a,0x5f1d9ba5c49d877f,0xa221e6bddc52370b,
  0x5a8a2150f1199d10,0xa646c4ced5ebfb52,0xed78145bce5f13b5,
  0x535abdf47e23045b,0x1f495b2fc7c16f0c]

-- Each vector lies in the packed GF32 subfield, using only one bit of
-- each byte. A six-bit table index selects eight coordinates at once.
-- Reuse the conversion table after the last column has been folded.
private def generators (depth : Nat) : EvmStmt :=
  let basis := cantor.map P3Wide.pack64
  seqList ((List.range depth).map fun j =>
    let v := (List.range (min (j+1) 8)).foldl
      (fun x b => x ||| (basis[j-b]! <<< b)) 0
    let start := table + 2048*(j/6)
    let n := 2^(j%6)
    seqList ([if n == 1 then put start (c 0) else .skip, c v] ++
      ((List.range n).map fun i =>
        put (start + 32*(n+i)) (eXor (g (start + 32*i)) (dup 1))) ++ [pop]))

private def selectors (start output count bits depth : Nat) : EvmStmt :=
  let chunk (shift : Nat) :=
    let lookup (i : Nat) :=
      let j := 6*i + shift
      let x := if j < 5 then eShl (g idx) (c (5-j)) else eShr (g idx) (c (j-5))
      eMload (add (eAnd x (c 2016)) (table+2048*i))
    let packed := (List.range ((depth-shift-1)/6)).foldl
      (fun x i => eXor x (lookup (i+1))) (lookup 0)
    -- Stack suffix [mask, packed]. Extract consecutive selector planes.
    seqList ([packed] ++
      ((List.range (min 8 (bits-shift))).map fun i =>
        let plane := if i == 0 then dup 2 else eShr (dup 2) (c i)
        mstore (add (g dst) (32*(bits-shift-i-1))) (eAnd plane (dup 2))) ++ [pop])
  seqList [
    put src (c start), put dst (c output), c P3Wide.mask,
    whileDo (eLt (g src) (c (start + 4*count))) (seqList [
      put idx (eShr (eCalldataLoad (g src)) (c 224)),
      check (eLt (g idx) (c (2^depth))),
      chunk 0, if bits > 8 then chunk 8 else .skip,
      inc src 4, inc dst (32*bits)]),pop]

-- Trees are (queries, first fold draw, columns, index bits, selector bits);
-- the first carries base-field rows, the rest extension rows of one width.
def framed (big : Bool) (drawBytes : Nat) (trees : List (Nat × Nat × Nat × Nat × Nat)) :
    EvmProg :=
  let counts := trees.map fun t => t.1
  let total := counts.sum
  let draws := drawBytes + 4*total
  let before (i : Nat) := (counts.take i).sum
  let base := (trees.head?.map fun t => t.2.2.1).getD 16
  let columns := ((trees.drop 1).head?.map fun t => t.2.2.1).getD 16
  let rowBytes (i : Nat) := if i == 0 then 8*base else 24*columns
  let rowStart (i : Nat) := draws + ((List.range i).map fun j => (counts.getD j 0)*rowBytes j).sum
  let o := outAt big
  let points := o + 32*total
  let selectorsAt (i : Nat) :=
    points + ((List.range i).map fun j => 32*(trees.getD j (0,0,0,0,0)).2.2.2.2*(counts.getD j 0)).sum
  let depth := (trees.map fun t => t.2.2.2.1).foldl max 0
  { fns := P3Wide.fns ++ #[weights, group big true base, group big false columns]
    main := seqList ([
      check (eIsZero eCallvalue),
      check (eEq eCalldataSize (c (rowStart trees.length))),
      P3Wide.init table] ++
      trees.zipIdx.map (fun (t, i) =>
        process big t.1 t.2.1 (rowStart i) (o+32*before i) t.2.2.1 (i == 0)) ++
      [generators depth] ++
      trees.zipIdx.map (fun (t, i) =>
        selectors (drawBytes+4*before i) (selectorsAt i) t.1 t.2.2.2.2 t.2.2.2.1) ++
      [c (selectorsAt trees.length-o),c o,.halt .returnOp]) }

private def scheduled (n0 n1 n2 : Nat) (d0 d1 d2 : Nat) (bits0 bits1 : Nat)
    (drawBytes columns thirdDraw : Nat) : EvmProg :=
  framed false drawBytes
    [(n0, 11, 16, d0, bits0), (n1, 17, columns, d1, bits1), (n2, thirdDraw, columns, d2, 5)]

def prog (rate : Nat) : EvmProg :=
  if rate == 5 then scheduled 43 31 22 18 16 15 13 9 768 16 23
  else if rate == 8 then scheduled 27 22 17 21 19 18 13 9 768 16 23
  else { fns := #[], main := check (c 0) }

-- ExitP binds 15 packed variables as 5, 4 and a final 6: 23 base rows of
-- 32 symbols (fold draws 11 to 15, 10 selector bits of an 18-bit index),
-- then 17 rows of 16 extension symbols (draws 18 to 21, 6 bits of 17). 28
-- draws.
-- `exitAt n0 n1` folds `n0` and `n1` queries; the deployed `exit1` 23 and 17.
def exitAt (n0 n1 : Nat) : EvmProg :=
  framed true (28*24) [(n0, 11, 32, 18, 10), (n1, 18, 16, 17, 6)]

def exit1 : EvmProg := exitAt 23 17

theorem prog_refines (rate : Nat) (code : ByteArray)
    (hc : (prog rate).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog rate).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines

theorem exit1_refines (code : ByteArray)
    (hc : exit1.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (exit1.eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms exit1_refines
end Dreggference.Evm.P3NativeFold
