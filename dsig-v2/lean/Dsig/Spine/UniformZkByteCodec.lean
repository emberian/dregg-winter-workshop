import Dsig.Spine.BinPcsVerify
import Dsig.Compiler.SlabCircuit

/-!
# `Dsig.Spine.UniformZkByteCodec` — Wire Parsers, Mask-Bank Algebra & Coprocessor Evaluators for `ZKU1`

Total, zero-Mathlib executable building blocks matching `dsig-slab`'s hiding `ZKU1` `SlabCircuitProof`
wire format (`SLP1` + `HiddenProof<WordAndProof>` + the multiplication, lookup and arx proofs'
counts, each `0` + `HiddenProof<WiringProof>` + `ZKU1` `ZkUniformOpening`) and coprocessor verifier evaluators (`WordAndCo`, `Wiring`, `ClaimBatch`, `ReservedLayout`).
-/

namespace Dsig.Spine.UniformZkByteCodec

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps Dsig.Emit Dsig.Spine.BinPcsVerify
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Compiler.SlabCircuit
open Dsig.ConcreteSecurity.BinPcsPlan (Target)

/-! ## 1. Low-Level Integer, Tag & Wire Decoders -/

def le32 (n : Nat) : Bytes := (List.range 4).map fun i => ((n >>> (8 * i)) % 256).toUInt8

def tagWord (s : String) : Bytes :=
  let bs := lbl s
  (bs ++ List.replicate (8 - bs.length) 0).take 8

/-- Smallest `k` such that `n ≤ 2^k` (with `ceilLog2 0 = 0`, `ceilLog2 1 = 0`). -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

def popcountGo : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => (if n % 2 = 1 then 1 else 0) + popcountGo fuel (n / 2)

def popcountNat (n : Nat) : Nat := popcountGo 64 n

def nextMultipleOf (n align : Nat) : Nat :=
  if align = 0 then n else ((n + align - 1) / align) * align

def lowZeroBitsGo : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 1 then 0 else 1 + lowZeroBitsGo fuel (n / 2)

def trailingZerosNat (n : Nat) : Nat :=
  if n = 0 then 64 else lowZeroBitsGo 64 n

namespace WireDec

def tag (s : String) : Dec Unit := fun bs =>
  match Dec.take 8 bs with
  | some (hd, rest) => if hd == tagWord s then some ((), rest) else none
  | none => none

def flag : Dec Nat := fun bs =>
  match Dec.word bs with
  | some (w, rest) => if w < 256 then some (w, rest) else none
  | none => none

def rounds : Dec (List (List E)) := fun bs =>
  match Dec.word bs with
  | none => none
  | some (cnt, s1) =>
    match Dec.word s1 with
    | none => none
    | some (w, s2) =>
      if (cnt == 0) != (w == 0) then none
      else if s2.length < cnt * w * 40 then none
      else Dec.many (Dec.many Dec.ext w) cnt s2

def quadRounds : Dec (List (E × E)) := fun bs =>
  match Dec.word bs with
  | none => none
  | some (cnt, s1) =>
    if s1.length < cnt * 80 then none
    else Dec.many Dec.pair cnt s1

def part (n : Nat) : Dec Bytes := Dec.take n

def finish : Dec Unit := fun bs =>
  if bs.isEmpty then some ((), []) else none

end WireDec

/-! ## 2. Wire Proof Structures & Canonical Parsers (`SLP1` + `ZKU1`) -/

structure HiddenProofWire (α : Type) where
  inner : α
  products : List E
  cross : List E
  opened : List E

structure WordAndProofWire where
  outer : List (List E)
  finals : E × E × E
  inner : List (E × E)
  segVal : E

structure WiringPartWire where
  sum : E
  rounds : List (E × E)
  value : E

structure WiringProofWire where
  parts : List WiringPartWire

structure ClaimBatchProofWire where
  rounds : List (E × E)
  value : E

/-- The hiding profiles (`BinZkProfile`), their wire id, transcript tag and plan target. -/
inductive BinZkProfile
  | everyday80
  | standard128
  | qrom148
  deriving DecidableEq, Repr

namespace BinZkProfile

def id : BinZkProfile → Nat
  | .everyday80 => 0
  | .standard128 => 1
  | .qrom148 => 2

def ofId? : Nat → Option BinZkProfile
  | 0 => some .everyday80
  | 1 => some .standard128
  | 2 => some .qrom148
  | _ => none

/-- The transcript tag of the opening's target (`uniform_target(profile).transcript_tag()`). -/
def targetTag : BinZkProfile → Nat
  | .everyday80 => 5
  | .standard128 => 1
  | .qrom148 => 3

/-- The target of the plan rows (`uniform_target`; `qrom148` takes the `qrom128` rows' shape). -/
def planTarget : BinZkProfile → Target
  | .everyday80 => .everyday80
  | .standard128 => .qrom128
  | .qrom148 => .qrom128

/-- The opening's Merkle digest width: its plan rows' (`uniform_target(profile).digest_width()`). -/
def digestBytes (p : BinZkProfile) : Nat := p.planTarget.digestBytes

end BinZkProfile

structure Zku1OpeningWire where
  profileId : Nat
  root : Bytes
  batch : ClaimBatchProofWire
  pcsBytes : Bytes
  pcs : BinPcsVerify.Proof

structure SlabProofWire where
  andProof : HiddenProofWire WordAndProofWire
  wiringProof : HiddenProofWire WiringProofWire
  opening : Zku1OpeningWire

def decodeHidden {α : Type} (decInner : Bytes → Option α) : Dec (HiddenProofWire α) := fun bs =>
  match Dec.word bs with
  | none => none
  | some (innerLen, s1) =>
    match Dec.take innerLen s1 with
    | none => none
    | some (innerBs, s2) =>
      let padLen := (8 - (innerLen % 8)) % 8
      match Dec.take padLen s2 with
      | none => none
      | some (padBs, s3) =>
        if !padBs.all (· == 0) then none else
        match decInner innerBs with
        | none => none
        | some inner =>
          match Dec.count (2 ^ 20) 120 s3 with
          | none => none
          | some (nProd, s4) =>
            match Dec.many Dec.ext nProd s4 with
            | none => none
            | some (prods, s5) =>
              match Dec.many Dec.ext nProd s5 with
              | none => none
              | some (cross, s6) =>
                match Dec.many Dec.ext nProd s6 with
                | none => none
                | some (opened, s7) => some (⟨inner, prods, cross, opened⟩, s7)

def decodeWordAndProof (bs : Bytes) : Option WordAndProofWire :=
  let body : Dec WordAndProofWire :=
    Dec.bnd WireDec.rounds fun outer =>
    Dec.bnd Dec.ext fun f0 =>
    Dec.bnd Dec.ext fun f1 =>
    Dec.bnd Dec.ext fun f2 =>
    Dec.bnd WireDec.quadRounds fun inner =>
    Dec.fmap (⟨outer, (f0, f1, f2), inner, ·⟩) Dec.ext
  match body bs with
  | some (pf, []) => some pf
  | _ => none

def decodeWiringPart : Dec WiringPartWire := fun bs =>
  match Dec.count (2 ^ 20) 80 bs with
  | none => none
  | some (nRounds, s1) =>
    match Dec.ext s1 with
    | none => none
    | some (sumV, s2) =>
      match Dec.many Dec.pair nRounds s2 with
      | none => none
      | some (rs, s3) =>
        match Dec.ext s3 with
        | none => none
        | some (val, s4) => some (⟨sumV, rs, val⟩, s4)

def decodeWiringProof (bs : Bytes) : Option WiringProofWire :=
  match Dec.vec (2 ^ 20) 88 decodeWiringPart bs with
  | some (parts, []) => some ⟨parts⟩
  | _ => none

/-- `ZkUniformOpening::from_bytes`: the root and the opening's digests at the width of the profile
the opening names. -/
def decodeZku1Opening (bs : Bytes) : Option Zku1OpeningWire :=
  match WireDec.tag "ZKU1" bs with
  | none => none
  | some ((), s1) =>
    match WireDec.flag s1 with
    | none => none
    | some (profId, s2) =>
      match BinZkProfile.ofId? profId with
      | none => none
      | some prof =>
      match Dec.take prof.digestBytes s2 with
      | none => none
      | some (root, s3) =>
        match Dec.word s3 with
        | none => none
        | some (nRounds, s4) =>
          if nRounds < 1 ∨ nRounds > 40 then none else
          if s4.length < nRounds * 80 + 40 then none else
          match Dec.many Dec.pair nRounds s4 with
          | none => none
          | some (bRounds, s5) =>
            match Dec.ext s5 with
            | none => none
            | some (bVal, pcsBs) =>
              match decodeProof prof.digestBytes pcsBs with
              | none => none
              | some pcs => some ⟨profId, root, ⟨bRounds, bVal⟩, pcsBs, pcs⟩

/-- Canonical `SLP1` decoder for word-AND-only `SlabCircuitProof` (`ZKU1`): the tag, the hidden
`WordAndCo` proof, the counts of multiplication, lookup and arx proofs (each `0`), the hidden
wiring proof and the length-prefixed opening (`SlabCircuitProof::to_bytes`; a proof with call
proofs is tagged `SLPC` and is not of this shape). -/
def decodeSlabProofWire (bs : Bytes) : Option SlabProofWire :=
  if bs.length > 16 * 1024 * 1024 then none else
  match WireDec.tag "SLP1" bs with
  | none => none
  | some ((), s1) =>
    match decodeHidden decodeWordAndProof s1 with
    | none => none
    | some (andPf, s2) =>
      match WireDec.flag s2 with
      | some (0, s3) =>
        match Dec.word s3 with
        | some (0, s4) =>
          match Dec.word s4 with
          | some (0, s4') =>
            match decodeHidden decodeWiringProof s4' with
            | none => none
            | some (wirPf, s5) =>
              match Dec.word s5 with
              | none => none
              | some (openLen, s6) =>
                match Dec.take openLen s6 with
                | some (openBs, []) =>
                  match decodeZku1Opening openBs with
                  | none => none
                  | some op => some ⟨andPf, wirPf, op⟩
                | _ => none
          | _ => none
        | _ => none
      | _ => none

/-! ## 3. Affine Mask-Bank Algebra (`Hid`) & Sumcheck Round Reductions -/

/-- Hidden value `c + ∑ (slot, coeff) * bank[slot]`, slots strictly ascending, nonzero coeffs. -/
structure Hid where
  c : E
  terms : List (Nat × E)
  deriving DecidableEq

structure SparseQuery where
  terms : List (Nat × E)
  value : E
  deriving DecidableEq

namespace Hid

def const (x : E) : Hid := ⟨x, []⟩
def slot (s : Nat) : Hid := ⟨zero, [(s, one)]⟩
def padded (sent : E) (s : Nat) : Hid := ⟨sent, [(s, one)]⟩
def isPublic (h : Hid) : Bool := h.terms.isEmpty

def mergeTerms : List (Nat × E) → List (Nat × E) → List (Nat × E)
  | [], ys => ys
  | xs, [] => xs
  | (i, a) :: xs, (j, b) :: ys =>
    if i == j then
      let s := CommRingOps.add a b
      if s == zero then mergeTerms xs ys else (i, s) :: mergeTerms xs ys
    else if i < j then (i, a) :: mergeTerms xs ((j, b) :: ys)
    else (j, b) :: mergeTerms ((i, a) :: xs) ys
termination_by xs ys => xs.length + ys.length

def add (x y : Hid) : Hid := ⟨CommRingOps.add x.c y.c, mergeTerms x.terms y.terms⟩

def scale (x : Hid) (k : E) : Hid :=
  if k == zero then const zero
  else ⟨CommRingOps.mul x.c k, x.terms.filterMap fun (s, v) =>
    let v' := CommRingOps.mul v k
    if v' == zero then none else some (s, v')⟩

end Hid

/-- Inverse of `X^2 + X = GF2_64(6)` in `GF(2^64)` (the common denominator of degree-3 Lagrange
weights on `{0, 1, X, X + 1}`). -/
def inv6GF64 : GF2_64 := GF2_64.ofNat 0x7FFFFFFFFFFFFFFB

theorem inv6GF64_spec : mul (GF2_64.ofNat 6) inv6GF64 = (one : GF2_64) := by decide

/-- Degree-3 Lagrange weights at `r` over `domain_node(0..=3) = {0, 1, X, X + 1}`. -/
def lagrangeDeg3 (r : E) : E × E × E × E :=
  let r0 := r
  let r1 := add r one
  let r2 := add r (ofLimb0 (GF2_64.ofNat 2))
  let r3 := add r (ofLimb0 (GF2_64.ofNat 3))
  let w0 := mulG (mul r1 (mul r2 r3)) inv6GF64
  let w1 := mulG (mul r0 (mul r2 r3)) inv6GF64
  let w2 := mulG (mul r0 (mul r1 r3)) inv6GF64
  let w3 := mulG (mul r0 (mul r1 r2)) inv6GF64
  (w0, w1, w2, w3)

/-- `Recorder::reduce_round` at degree `3`: `p(1) = claim + m0`, then Lagrange interpolation at `r`. -/
def reduceRoundDeg3 (claim m0 m2 m3 : Hid) (r : E) : Hid :=
  let (w0, w1, w2, w3) := lagrangeDeg3 r
  Hid.add (Hid.add (Hid.scale m0 w0) (Hid.scale (Hid.add claim m0) w1))
    (Hid.add (Hid.scale m2 w2) (Hid.scale m3 w3))

/-- `verify_quad_rounds` step on `Hid`: `m0 + (claim + m2 + m2 * r) * r`. -/
def reduceQuadRound (claim m0 m2 : Hid) (r : E) : Hid :=
  Hid.add m0 (Hid.scale (Hid.add (Hid.add claim m2) (Hid.scale m2 r)) r)

/-! ## 4. Multilinear Helpers & `WordAndCo` Exact Evaluators -/

def eqEval (a b : List E) : E :=
  (a.zip b).foldl (fun acc (x, y) => mul acc (add one (add x y))) one

def eqAtIndex (r : List E) (idx : Nat) : E :=
  (r.zipIdx).foldl (fun acc (x, t) => mul acc (if idx.testBit t then x else add one x)) one

def eqAtIndexSafe (r : List E) (idx : Nat) : E :=
  if r.length < 64 ∧ idx ≥ 2 ^ r.length then zero else eqAtIndex r idx

def eqTableGo : List E → List E → List E
  | [], cur => cur
  | r :: rs, cur =>
    let r0 := add one r
    eqTableGo rs (cur.map (mul · r0) ++ cur.map (mul · r))

def eqTable (r : List E) : Array E := (eqTableGo r [one]).toArray

def eqPrefixSum (a : List E) (limit : Nat) : E :=
  if limit == 0 then zero
  else if a.length < 64 && limit == 2 ^ a.length then one
  else
    let n := a.length
    let arr := a.toArray
    ((List.range n).reverse.foldl (fun (pref, acc) k =>
      let ak := arr.getD k zero
      if limit.testBit k then (mul pref ak, add acc (mul pref (add one ak)))
      else (mul pref (add one ak), acc)) (one, zero)).2

def eqInnerPrefix (a b : List E) (limit : Nat) : E :=
  if limit == 0 then zero
  else
    let n := a.length
    let aa := a.toArray
    let ba := b.toArray
    let pref := (List.range n).foldl (fun (ps : Array E) k =>
      let p := ps.getD k one
      ps.push (mul p (add one (add (aa.getD k zero) (ba.getD k zero))))) #[one]
    if n < 64 && limit == 2 ^ n then pref.getD n one
    else
      ((List.range n).reverse.foldl (fun (hiEq, acc) k =>
        let ak := aa.getD k zero
        let bk := ba.getD k zero
        let w0 := mul (add one ak) (add one bk)
        let w1 := mul ak bk
        if limit.testBit k then (mul hiEq w1, add acc (mul (mul hiEq w0) (pref.getD k one)))
        else (mul hiEq w0, acc)) (one, zero)).2

def constBitSum (w : BitVec 64) (eqRJ : Array E) : E :=
  let v := w.toNat
  (List.range 64).foldl (fun acc j => if v.testBit j then add acc (eqRJ.getD j zero) else acc) zero

def shiftSrcBit (op : SlabShiftOp) (dst : Nat) : Option Nat :=
  match op with
  | .id => some dst
  | .sll s => if dst ≥ s.toNat then some (dst - s.toNat) else none
  | .srl s => if dst + s.toNat < 64 then some (dst + s.toNat) else none
  | .sar s => some (min (dst + min s.toNat 63) 63)
  | .rotr32 s =>
    let half := if dst ≥ 32 then 32 else 0
    some (half + ((dst % 32) + (s.toNat % 32)) % 32)
  | .rotr64 s => some ((dst + s.toNat % 64) % 64)
  | .sll32 s =>
    let lane := dst % 32
    if lane ≥ s.toNat then some ((if dst ≥ 32 then 32 else 0) + lane - s.toNat) else none
  | .srl32 s =>
    let lane := dst % 32
    if lane + s.toNat < 32 then some ((if dst ≥ 32 then 32 else 0) + lane + s.toNat) else none
  | .sll16 s => if dst % 16 ≥ s.toNat then some (dst - s.toNat) else none

def shiftBilinear (op : SlabShiftOp) (eqRJ eqRhoJ : Array E) : E :=
  (List.range 64).foldl (fun acc dst =>
    match shiftSrcBit op dst with
    | some src => add acc (mul (eqRJ.getD dst zero) (eqRhoJ.getD src zero))
    | none => acc) zero

structure BlockPlace where
  block : UniformRowBlock
  rowBase : Nat
  tplVars : Nat
  instVars : Nat

structure RowLayoutInfo where
  flatBase : Nat
  flatVars : Nat
  blocks : List BlockPlace
  totalSpan : Nat

def rowLayoutOf (c : SlabCircuit) : RowLayoutInfo :=
  let f := c.andRows.length
  let activeBlocks := c.blocks.filter fun b => b.count > 0 && !b.templateAndRows.isEmpty
  if activeBlocks.isEmpty then
    let fv := if f == 0 then 0 else ceilLog2 f
    ⟨0, fv, [], f⟩
  else
    let flatItem : List (Nat × Option (UniformRowBlock × Nat × Nat)) :=
      if f > 0 then [(ceilLog2 f, none)] else []
    let blkItems : List (Nat × Option (UniformRowBlock × Nat × Nat)) :=
      activeBlocks.map fun b =>
        let tv := ceilLog2 b.templateAndRows.length
        let iv := ceilLog2 b.count
        (tv + iv, some (b, tv, iv))
    let sorted := (flatItem ++ blkItems).mergeSort (fun x y => decide (x.1 ≥ y.1))
    let st := sorted.foldl (fun (cur, fb, fv, bsRev) (vs, item) =>
      let cur' := cur + 2 ^ vs
      match item with
      | none => (cur', cur, vs, bsRev)
      | some (b, tv, iv) => (cur', fb, fv, ⟨b, cur, tv, iv⟩ :: bsRev)) (0, 0, 0, [])
    ⟨st.2.1, st.2.2.1, st.2.2.2.reverse, st.1⟩

def evalIDot (c : SlabCircuit) (rl : RowLayoutInfo) (tauI rI : List E) : E :=
  let f := c.andRows.length
  let flatAcc :=
    if f == 0 then zero else
    let fv := rl.flatVars
    let hi := mul (eqAtIndex (tauI.drop fv) (rl.flatBase >>> fv))
                  (eqAtIndex (rI.drop fv) (rl.flatBase >>> fv))
    mul hi (eqInnerPrefix (tauI.take fv) (rI.take fv) f)
  rl.blocks.foldl (fun acc bp =>
    let tv := bp.tplVars
    let cv := tv + bp.instVars
    let hi := mul (eqAtIndex (tauI.drop cv) (bp.rowBase >>> cv))
                  (eqAtIndex (rI.drop cv) (bp.rowBase >>> cv))
    let tDot := eqInnerPrefix (tauI.take tv) (rI.take tv) bp.block.templateAndRows.length
    let rDot := eqInnerPrefix ((tauI.drop tv).take bp.instVars) ((rI.drop tv).take bp.instVars) bp.block.count
    add acc (mul hi (mul tDot rDot))) flatAcc

def computeConstSum (c : SlabCircuit) (rl : RowLayoutInfo) (eqRJ : Array E) (rI : List E) (gamma : E) : E :=
  let g2 := mul gamma gamma
  let f := c.andRows.length
  let flatAcc :=
    if f == 0 then zero else
    let fv := rl.flatVars
    let flatScale := eqAtIndex (rI.drop fv) (rl.flatBase >>> fv)
    let eqFlat := eqTable (rI.take fv)
    (c.andRows.zipIdx).foldl (fun acc (row, i) =>
      let ei := mul flatScale (eqFlat.getD i zero)
      let sa := if row.a.constWord == 0#64 then zero else mul ei (constBitSum row.a.constWord eqRJ)
      let sb := if row.b.constWord == 0#64 then zero else mul (mul ei gamma) (constBitSum row.b.constWord eqRJ)
      let sc := if row.c.constWord == 0#64 then zero else mul (mul ei g2) (constBitSum row.c.constWord eqRJ)
      add acc (add sa (add sb sc))) zero
  rl.blocks.foldl (fun acc bp =>
    let blk := bp.block
    let tv := bp.tplVars
    let cv := tv + bp.instVars
    let blockScale := eqAtIndex (rI.drop cv) (bp.rowBase >>> cv)
    let eqRT := eqTable (rI.take tv)
    let rR := (rI.drop tv).take bp.instVars
    let eqRR := eqTable rR
    let blkSum := (List.range blk.count).foldl (fun accR inst =>
      let er := eqRR.getD inst zero
      let instSum := (blk.templateAndRows.zipIdx).foldl (fun accT (trow, t) =>
        let et := eqRT.getD t zero
        let irow := blk.instAnd inst trow
        let sa := if irow.a.constWord == 0#64 then zero else constBitSum irow.a.constWord eqRJ
        let sb := if irow.b.constWord == 0#64 then zero else mul gamma (constBitSum irow.b.constWord eqRJ)
        let sc := if irow.c.constWord == 0#64 then zero else mul g2 (constBitSum irow.c.constWord eqRJ)
        add accT (mul et (add sa (add sb sc)))) zero
      add accR (mul er instSum)) zero
    add acc (mul blockScale blkSum)) flatAcc

def linTermsWeight (lin : SlabLin) (coeff : E) (eqRJ eqRhoJ : Array E) (rhoW : List E) : E :=
  lin.terms.foldl (fun acc (wIdx, op) =>
    add acc (mul coeff (mul (eqAtIndex rhoW wIdx) (shiftBilinear op eqRJ eqRhoJ)))) zero

def evalStepWeight (c : SlabCircuit) (rl : RowLayoutInfo) (eqRJ : Array E) (rI : List E)
    (eqRhoJ : Array E) (rhoW : List E) (gamma : E) : E :=
  let g2 := mul gamma gamma
  let f := c.andRows.length
  let flatAcc :=
    if f == 0 then zero else
    let fv := rl.flatVars
    let flatScale := eqAtIndex (rI.drop fv) (rl.flatBase >>> fv)
    let eqFlat := eqTable (rI.take fv)
    (c.andRows.zipIdx).foldl (fun acc (row, i) =>
      let ei := mul flatScale (eqFlat.getD i zero)
      let sa := linTermsWeight row.a ei eqRJ eqRhoJ rhoW
      let sb := linTermsWeight row.b (mul ei gamma) eqRJ eqRhoJ rhoW
      let sc := linTermsWeight row.c (mul ei g2) eqRJ eqRhoJ rhoW
      add acc (add sa (add sb sc))) zero
  rl.blocks.foldl (fun acc bp =>
    let blk := bp.block
    let tv := bp.tplVars
    let cv := tv + bp.instVars
    let blockScale := eqAtIndex (rI.drop cv) (bp.rowBase >>> cv)
    let eqRT := eqTable (rI.take tv)
    let rR := (rI.drop tv).take bp.instVars
    let eqRR := eqTable rR
    let blkSum := (List.range blk.count).foldl (fun accR inst =>
      let er := eqRR.getD inst zero
      let instSum := (blk.templateAndRows.zipIdx).foldl (fun accT (trow, t) =>
        let et := eqRT.getD t zero
        let irow := blk.instAnd inst trow
        let sa := linTermsWeight irow.a et eqRJ eqRhoJ rhoW
        let sb := linTermsWeight irow.b (mul et gamma) eqRJ eqRhoJ rhoW
        let sc := linTermsWeight irow.c (mul et g2) eqRJ eqRhoJ rhoW
        add accT (add sa (add sb sc))) zero
      add accR (mul er instSum)) zero
    add acc (mul blockScale blkSum)) flatAcc

/-! ## 5. `Wiring` (`pubIoWords`) Exact Evaluators -/

structure FixedWordSliceSpec where
  startBit : Nat
  strideWords : Nat
  values : List Nat

structure WiringSpec where
  fixedWords : List (Nat × Nat)
  fixedWordSlices : List FixedWordSliceSpec

def coalescePubIoGo : Nat → List (Nat × Nat) → List (Nat × Nat) → List FixedWordSliceSpec → WiringSpec
  | 0, _, fw, fs => ⟨fw.reverse, fs.reverse⟩
  | _, [], fw, fs => ⟨fw.reverse, fs.reverse⟩
  | fuel + 1, (w0, v0) :: rest, fw, fs =>
    let rec takeRun (expect : Nat) : List (Nat × Nat) → List Nat × List (Nat × Nat)
      | (w, v) :: tl =>
        if w == expect then
          let (vs, rem) := takeRun (expect + 1) tl
          (v :: vs, rem)
        else ([], (w, v) :: tl)
      | [] => ([], [])
    let (tailVals, rem) := takeRun (w0 + 1) rest
    let vals := v0 :: tailVals
    if vals.length ≥ 2 then
      coalescePubIoGo fuel rem fw (⟨w0 * 64, 1, vals⟩ :: fs)
    else
      coalescePubIoGo fuel rem ((w0, v0) :: fw) fs

def wiringOfPubIo (pubIoWords : List Nat) (pubIo : Array UInt64) : WiringSpec :=
  let pairs := (pubIoWords.zipIdx).map fun (w, i) => (w, (pubIo.getD i 0).toNat)
  coalescePubIoGo pairs.length pairs [] []

def WiringSpec.isEmpty (w : WiringSpec) : Bool :=
  w.fixedWords.isEmpty && w.fixedWordSlices.isEmpty

def wiringHeaderBytes (w : WiringSpec) : Bytes :=
  if w.isEmpty then le64 0 ++ le64 0
  else
    let counts := [0, 0, 0, w.fixedWords.length, 0, 0, 0, 0, w.fixedWordSlices.length].flatMap le64
    let fwBs := w.fixedWords.flatMap fun (wp, v) => le64 wp ++ le64 v
    let fsBs := w.fixedWordSlices.flatMap fun fs =>
      le64 fs.startBit ++ le64 fs.strideWords ++ le64 fs.values.length ++ fs.values.flatMap le64
    counts ++ fwBs ++ fsBs

structure PlacedWiringBlock where
  /-- `0` = `FixedWords`, `idx + 1` = `FixedWordSlice idx`. -/
  kind : Nat
  base : Nat
  kv : Nat
  vars : Nat

def placeWiringBlocks (w : WiringSpec) : List PlacedWiringBlock × Nat :=
  let fwItem : List (Nat × Nat × Nat) :=
    if w.fixedWords.isEmpty then [] else
      let kv := ceilLog2 w.fixedWords.length
      [(0, kv, 6 + kv)]
  let fsItems : List (Nat × Nat × Nat) :=
    (w.fixedWordSlices.zipIdx).filterMap fun (fs, idx) =>
      if fs.values.isEmpty then none else
        let kv := ceilLog2 fs.values.length
        some (idx + 1, kv, 6 + kv)
  let sorted := (fwItem ++ fsItems).mergeSort fun a b =>
    if a.2.2 != b.2.2 then decide (a.2.2 > b.2.2) else decide (a.1 ≤ b.1)
  let (cur, placedRev) := sorted.foldl (fun (cur, accRev) (kind, kv, vars) =>
    (cur + 2 ^ vars, ⟨kind, cur, kv, vars⟩ :: accRev)) (0, [])
  (placedRev.reverse, ceilLog2 (max cur 1))

def wiringTarget (w : WiringSpec) (blocks : List PlacedWiringBlock) (r : List E) : E :=
  if w.isEmpty then zero else
  let eqR6 := eqTable (r.take 6)
  blocks.foldl (fun acc blk =>
    let hi := eqAtIndexSafe (r.drop blk.vars) (blk.base >>> blk.vars)
    if hi == zero then acc else
    let rK := (r.drop 6).take blk.kv
    let vals : List Nat :=
      if blk.kind == 0 then w.fixedWords.map Prod.snd
      else match w.fixedWordSlices[blk.kind - 1]? with
        | some fs => fs.values
        | none => []
    let contrib := (vals.zipIdx).foldl (fun s (v, k) =>
      if v == 0 then s else
      let ek := eqAtIndex rK k
      let bv := (List.range 64).foldl (fun bacc b =>
        if v.testBit b then add bacc (eqR6.getD b zero) else bacc) zero
      add s (mul ek bv)) zero
    add acc (mul hi contrib)) zero

def wiringWeightAtRho (w : WiringSpec) (blocks : List PlacedWiringBlock) (r rho : List E) : E :=
  if w.isEmpty then zero else
  let eqR6Rho6 := eqInnerPrefix (r.take 6) (rho.take 6) 64
  let wordRho := rho.drop 6
  blocks.foldl (fun acc blk =>
    let hi := eqAtIndexSafe (r.drop blk.vars) (blk.base >>> blk.vars)
    if hi == zero then acc else
    let rK := (r.drop 6).take blk.kv
    let contrib :=
      if blk.kind == 0 then
        (w.fixedWords.zipIdx).foldl (fun s ((wp, _), k) =>
          add s (mul (eqAtIndex rK k) (eqAtIndex wordRho wp))) zero
      else match w.fixedWordSlices[blk.kind - 1]? with
        | none => zero
        | some fs =>
          (List.range fs.values.length).foldl (fun s k =>
            let wp := (fs.startBit >>> 6) + k * fs.strideWords
            add s (mul (eqAtIndex rK k) (eqAtIndex wordRho wp))) zero
    add acc (mul hi (mul eqR6Rho6 contrib))) zero

/-! ## 6. `ReservedLayout` Placement for Single-Segment `SlabCircuit` -/

structure PlacedPiece where
  freeVars : Nat
  logWordOff : Nat
  comWordOff : Nat

structure ReservedPlacement where
  segVars : Nat
  layoutBitVars : Nat
  committedVars : Nat
  pieces : List PlacedPiece
  bankRanges : List (Nat × Nat) -- `(start, len)` in table words
  bankWords : Nat

def alignedBlocksGo : Nat → Nat → Nat → Array (List Nat) → Array (List Nat)
  | 0, _, _, bs => bs
  | fuel + 1, pos, endPos, bs =>
    if pos ≥ endPos then bs else
    let align := if pos == 0 then 2 ^ ceilLog2 (max endPos 1) else 2 ^ trailingZerosNat pos
    let room := 2 ^ Nat.log2 (endPos - pos)
    let len := min align room
    let k := Nat.log2 len
    let bs' := bs.set! k (pos :: bs.getD k [])
    alignedBlocksGo fuel (pos + len) endPos bs'

def insertAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertAsc x ys

def popSmallestGe (w maxW : Nat) (buckets : Array (List Nat)) : Option (Nat × Nat × Array (List Nat)) :=
  let rec go (k : Nat) : Nat → Option (Nat × Nat × Array (List Nat))
    | 0 => none
    | fuel + 1 =>
      match buckets.getD k [] with
      | off :: rest => some (k, off, buckets.set! k rest)
      | [] => go (k + 1) fuel
  go w (maxW + 1 - w)

def splitDown (k w off : Nat) (buckets : Array (List Nat)) : Array (List Nat) :=
  let rec go (curK : Nat) (bs : Array (List Nat)) : Nat → Array (List Nat)
    | 0 => bs
    | fuel + 1 =>
      if curK ≤ w then bs else
      let k' := curK - 1
      let buddy := off + 2 ^ k'
      go k' (bs.set! k' (insertAsc buddy (bs.getD k' []))) fuel
  go k buckets (k - w)

def placeLevel (wordVars w : Nat) : List Nat → Array (List Nat) → List PlacedPiece → List Nat →
    Option (Array (List Nat) × List PlacedPiece × List Nat)
  | [], buckets, acc, nextRev => some (buckets, acc, nextRev.reverse)
  | logOff :: rest, buckets, acc, nextRev =>
    match popSmallestGe w wordVars buckets with
    | some (k, off, b1) =>
      let b2 := splitDown k w off b1
      placeLevel wordVars w rest b2 (⟨w, logOff, off⟩ :: acc) nextRev
    | none =>
      if w == 0 then none else
      let w' := w - 1
      placeLevel wordVars w rest buckets acc ((logOff + 2 ^ w') :: logOff :: nextRev)

def placeLevels (wordVars : Nat) : Nat → List Nat → Array (List Nat) → List PlacedPiece →
    Option (List PlacedPiece)
  | 0, cur, buckets, acc =>
    match placeLevel wordVars 0 cur buckets acc [] with
    | some (_, acc', []) => some acc'
    | _ => none
  | w + 1, cur, buckets, acc =>
    match placeLevel wordVars (w + 1) cur buckets acc [] with
    | none => none
    | some (b', acc', next) => placeLevels wordVars w next b' acc'

/-- Exact `Layout::place_with_reserved` for a single untiled `"words"` segment of `segVars` bits,
with the bank's end aligned to a row (`dsig_slab::zk`): the pieces start on a fresh row after it. -/
def placeWithReserved (segVars layoutBitVars committedVars dataRows rowBits padBits bankWords : Nat) :
    Option ReservedPlacement :=
  let wordVars := committedVars - 6
  let rowLen := 2 ^ rowBits
  let padLen := 2 ^ padBits
  let freeIvs := (List.range dataRows).map fun u => (u * rowLen + padLen, (u + 1) * rowLen)
  let (remBank, bankRev, remFreeRev) := freeIvs.foldl
    (fun (rem, bAcc, fAcc) (s, e) =>
      if rem > 0 then
        let take := min rem (e - s)
        let endAl := min (nextMultipleOf (s + take) rowLen) e
        let fAcc' := if endAl < e then (endAl, e) :: fAcc else fAcc
        (rem - take, (s, take) :: bAcc, fAcc')
      else (0, bAcc, (s, e) :: fAcc)) (bankWords, [], [])
  if remBank > 0 then none else
  let remFree := remFreeRev.reverse
  let freeTotal := remFree.foldl (fun acc (s, e) => acc + (e - s)) 0
  let segWordVars := segVars - 6
  if 2 ^ segWordVars > freeTotal then none else
  let emptyB : Array (List Nat) := Array.replicate (wordVars + 1) []
  let bRaw := remFree.foldl (fun bs (s, e) => alignedBlocksGo (e - s + 1) s e bs) emptyB
  let buckets := bRaw.map fun xs => xs.mergeSort (fun a b => decide (a ≤ b))
  match placeLevels wordVars segWordVars [0] buckets [] with
  | none => none
  | some placed =>
    let sorted := placed.mergeSort (fun a b => decide (a.comWordOff ≤ b.comWordOff))
    some ⟨segVars, layoutBitVars, committedVars, sorted, bankRev.reverse, bankWords⟩

def bankWordIndex (rp : ReservedPlacement) (wordOffset : Nat) : Nat :=
  let rec go (rem : Nat) : List (Nat × Nat) → Nat
    | [] => 0
    | (s, len) :: rest => if rem < len then s + rem else go (rem - len) rest
  go wordOffset rp.bankRanges

def bankIndexMask (rp : ReservedPlacement) : Nat :=
  rp.bankRanges.foldl (fun m (s, len) =>
    (List.range len).foldl (fun m2 i => m2 ||| (s + i)) m) 0

/-- `sum_t term.weight_at(r)` for one logical point `z` of length `rp.layoutBitVars` (`terms_of`). -/
def reservedTermsWeightAt (rp : ReservedPlacement) (z r : List E) : E :=
  let f := eqAtIndex (z.drop rp.segVars) 0
  if f == zero then zero else
  let zBits := z.take 6
  let zWords := (z.drop 6).take (rp.segVars - 6)
  let rBits := r.take 6
  let rWords := r.drop 6
  let comWordVars := rp.committedVars - 6
  let bitWt := eqEval zBits rBits
  rp.pieces.foldl (fun acc p =>
    let c := mul f (eqAtIndex (zWords.drop p.freeVars) (p.logWordOff >>> p.freeVars))
    if c == zero then acc else
    let hiSel := eqAtIndex (rWords.drop p.freeVars) (p.comWordOff >>> p.freeVars)
    let loEq := eqEval (zWords.take p.freeVars) (rWords.take p.freeVars)
    let _ := comWordVars
    add acc (mul c (mul bitWt (mul loEq hiSel)))) zero

/-! ## 7. Basic Codec Soundness Lemmas -/

theorem Dec.take_len {n : Nat} {bs hd rest : Bytes} (h : Dec.take n bs = some (hd, rest)) :
    hd.length = n := by
  unfold Dec.take at h
  dsimp only at h
  split at h
  · rename_i hlen
    injection h with hpair
    rw [← (Prod.mk.inj hpair).1]
    exact hlen
  · cases h

theorem WireDec.tag_eq_none (s : String) (bs : Bytes) (h : bs.take 8 ≠ tagWord s) :
    WireDec.tag s bs = none := by
  unfold WireDec.tag Dec.take
  dsimp only
  by_cases hlen : (bs.take 8).length = 8
  · simp only [hlen, ↓reduceIte, beq_iff_eq, h]
  · simp only [hlen, ↓reduceIte]

theorem decodeSlabProofWire_bad_slp_tag (bs : Bytes) (h : bs.take 8 ≠ tagWord "SLP1") :
    decodeSlabProofWire bs = none := by
  unfold decodeSlabProofWire
  split
  · rfl
  · rw [WireDec.tag_eq_none "SLP1" bs h]

theorem decodeZku1Opening_bad_tag (bs : Bytes) (h : bs.take 8 ≠ tagWord "ZKU1") :
    decodeZku1Opening bs = none := by
  unfold decodeZku1Opening
  rw [WireDec.tag_eq_none "ZKU1" bs h]

#assert_std_axioms inv6GF64_spec Dec.take_len WireDec.tag_eq_none
  decodeSlabProofWire_bad_slp_tag decodeZku1Opening_bad_tag

end Dsig.Spine.UniformZkByteCodec
