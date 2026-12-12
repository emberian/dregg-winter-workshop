import PanZk.Zkvm.SemVmRegionsEmit
import Dsig.Spine.BinPcsVerify

/-! # `PanZk.Zkvm.SemVmTranscript` — the `BinPcs` verifier's transcript as a `sem_vm` program

`Dsig.Spine.BinPcsVerify.coins` replays a TurboSHAKE256 duplex (`Transcript`): every `absorb`
appends `len | label | len | data` to one byte stream `S`, the sponge permuting every 136 bytes,
and every `refill` permutes a copy of the sponge padded at its position (`0x1C` there, `0x80` at
byte 135) and appends `"squeeze" | block` to `S`. For a plan-table row, a protocol label and a
claim count, every position in `S` is a constant: which bytes are labels and lengths, which are the
proof's (and the statement's) data, which are squeezed blocks, and where each refill happens.

`txLayout` computes that layout from the row, the way `coins` walks it, and `txLanes` the
permutations in the order the duplex makes them: one *absorb* lane per 136-byte chunk of `S`
(the last chunk, partly filled, too, so its constants are checked), and before the chunk a refill
falls in, one *refill* lane.

The program `txBook` has two regions. The entry calls the head of region `1`, a chain of lanes
(adjacent calls, `SP.callNext`) carrying the sponge's 25 words, the last squeezed block's 17 words
(the challenges, read by whatever the chain calls) and a 4-word hash `h_u`. Lane `u`:

* reads its 42-word template from the arena and checks that `H(template_u ‖ h_{u+1}) = h_u`,
  `H` a three-block sponge over the permutation port, so the templates are the compiled ones: `h_0`
  is a constant of the entry, and each lane passes `h_{u+1}` to the next;
* reads its chunk of `S` from the arena (`S` is advice: the prover writes the stream) and forms
  `V = (C & A) ^ B`. An absorb lane's `A, B` are the chunk's constant mask and constants, so
  `V = 0` says every label and length byte is the protocol's; it permutes `st ^ C`. A refill lane's
  `A, B` are the prefix mask below the refill's position and the padding, so it permutes the copy
  `st ^ V`, keeps `st`, and checks that `S` holds the squeezed block where the duplex absorbs it
  (byte offset `p + 7`: the block's words shifted by `(p + 7) mod 8` bytes, three conditional
  shifts on the template's bits of it).

What binds each part of `S`: the labels and lengths by the templates (absorb lanes), each
squeezed block by the refill lane that squeezes it, and the data bytes by being absorbed: they are
the proof, and every later challenge is a function of them. -/

namespace PanZk.Zkvm.SemVmTranscript

open PanZk.Zkvm.SemVmRegionsEmit
open Dsig.Spine.BinPcsVerify (lbl le64 descriptor)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit (KeccakState keccakP12 xorLaneKs getLaneKs)

set_option autoImplicit false

/-! ## 1. The stream's layout -/

/-- A byte of the stream: a constant, a data byte, or a byte of a squeezed block. -/
inductive SB where
  | c (b : UInt8)
  | d
  | q
  deriving DecidableEq, Repr, Inhabited

/-- An event of the transcript: an absorb (its bytes) or a refill. -/
inductive Ev where
  | abs (bs : List SB)
  | rf
  deriving Repr

/-- `absorb(label, data)` with `n` data bytes the program does not know. -/
def absD (label : String) (n : Nat) : Ev :=
  .abs ((le64 (lbl label).length ++ lbl label ++ le64 n).map .c ++ List.replicate n .d)

/-- `absorb(label, data)` with constant data. -/
def absC (label : String) (data : List UInt8) : Ev :=
  .abs ((le64 (lbl label).length ++ lbl label ++ le64 data.length ++ data).map .c)

/-- A challenge: the refill whose block it reads and the first of its words (`n` words). -/
structure Chal where
  name : String
  refill : Nat
  word : Nat
  n : Nat
  deriving Repr

/-- The events of `coins` for row `r`, protocol label `proto` and `nClaims` claims (points of
`r.bitVars` coordinates, a final polynomial of `2^finalVars + 1` coefficients), with the
challenges each refill serves. The buffer state is `(refills so far, words left in the block)`. -/
def txEvents (r : Row) (proto : List UInt8) (nClaims : Nat) : List Ev × List Chal :=
  let open_ : List Ev :=
    [absC "dsig-v2/bin-transcript" proto, absC "binpcs/params" (descriptor r), absD "binpcs/root0" 50,
      absC "binpcs/num_claims" (le64 nClaims)] ++
    (List.range nClaims).flatMap (fun _ => [absD "binpcs/point" (40 * r.bitVars), absD "binpcs/value" 40]) ++
    (List.range nClaims).map (fun _ => absD "binpcs/lanes" (64 * 40))
  -- After an absorb the buffer is empty: the next challenge refills.
  let ext (name : String) (st : Nat × Nat) : List Ev × List Chal × (Nat × Nat) :=
    if st.2 < 5 then ([.rf], [⟨name, st.1, 0, 5⟩], (st.1 + 1, 12))
    else ([], [⟨name, st.1 - 1, 17 - st.2, 5⟩], (st.1, st.2 - 5))
  let word (name : String) (st : Nat × Nat) : List Ev × List Chal × (Nat × Nat) :=
    if st.2 < 1 then ([.rf], [⟨name, st.1, 0, 1⟩], (st.1 + 1, 16))
    else ([], [⟨name, st.1 - 1, 17 - st.2, 1⟩], (st.1, st.2 - 1))
  let seq (acc : List Ev × List Chal × (Nat × Nat)) (x : List Ev × List Chal × (Nat × Nat)) :=
    (acc.1 ++ x.1, acc.2.1 ++ x.2.1, x.2.2)
  let st0 : List Ev × List Chal × (Nat × Nat) := (open_, [], (0, 0))
  let eta := ext "eta" st0.2.2
  let st1 := seq st0 eta
  let st1 := seq st1 (ext "alpha" st1.2.2)
  -- the fold rounds, stage by stage, an inner root between stages
  let nStages := r.folds.length
  let stF := (List.range nStages).foldl (fun st s =>
    let k := r.folds.getD s 0
    let st := (List.range k).foldl (fun st _ =>
      let st := (st.1 ++ [absD "binpcs/sumcheck" 80, absD "binpcs/fold_terms" 80], st.2.1, (st.2.2.1, 0))
      let st := seq st (ext "alpha_j" st.2.2)
      seq st (ext "beta_j" st.2.2)) st
    if s + 1 < nStages then (st.1 ++ [absD "binpcs/inner_root" 50], st.2.1, (st.2.2.1, 0)) else st) st1
  let stT := (stF.1 ++ [absD "binpcs/final" (40 * (2 ^ r.finalVars + 1))], stF.2.1, (stF.2.2.1, 0))
  let stT := (List.range r.finalVars).foldl (fun st _ =>
    let st := (st.1 ++ [absD "binpcs/sumcheck" 80], st.2.1, (st.2.2.1, 0))
    seq st (ext "r_j" st.2.2)) stT
  let stP := if 0 < r.powBits then
      let st := (stT.1 ++ [absD "binpcs/pow" 8], stT.2.1, (stT.2.2.1, 0))
      seq st (word "pow" st.2.2)
    else stT
  let bits := r.shape.d0 - r.folds.headD 0
  let stQ := if bits = 0 then stP else
    (List.range r.queries).foldl (fun st _ => seq st (word "query" st.2.2)) stP
  (stQ.1, stQ.2.1)

/-- The stream and the refill positions. -/
def txStream (evs : List Ev) : List SB × List Nat :=
  let r := evs.foldl (fun (acc : Array SB × Array Nat) e =>
    match e with
    | .abs bs => (acc.1 ++ bs.toArray, acc.2)
    | .rf => (acc.1 ++ ((lbl "squeeze").map SB.c).toArray ++ (List.replicate 136 SB.q).toArray,
        acc.2.push acc.1.size)) (#[], #[])
  (r.1.toList, r.2.toList)

/-! ## 2. The lanes and their templates -/

/-- A permutation of the duplex: absorb chunk `a`, or the refill at stream position `p` (in
chunk `a`). -/
inductive Lane where
  | absorb (a : Nat)
  | refill (a p : Nat)
  deriving DecidableEq, Repr

/-- The lanes in the duplex's order. -/
def txLanes (n : Nat) (refills : List Nat) : List Lane :=
  let r := refills.foldl (fun (acc : Array Lane × Nat) p =>
    let fill := (List.range (p / 136 - acc.2)).map fun i => Lane.absorb (acc.2 + i)
    (acc.1 ++ fill.toArray |>.push (.refill (p / 136) p), p / 136)) (#[], 0)
  let last := (n + 135) / 136
  (r.1 ++ ((List.range (last - r.2)).map fun i => Lane.absorb (r.2 + i)).toArray).toList

/-- A word from 8 bytes, little-endian. -/
def wordOf (bs : List UInt8) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 8).foldl (fun acc i => acc + (bs.getD i 0).toNat * 2 ^ (8 * i)) 0)

def onesW : BitVec 64 := BitVec.allOnes 64

/-- The stream's byte `i` (a constant `0` past its end). -/
def sbAt (s : Array SB) (i : Nat) : SB := if h : i < s.size then s[i] else .c 0

/-- The 42 template words of a lane: `mode, cellA, parA, cellB, parB`, the three bits of `o` as
masks, then `A[17]`, `B[17]`.
`S` starts at arena cell `0`; chunk `a` is words `17a ..`, so its first cell is `17a / 2` and its
parity `a mod 2`; a refill's block starts at word `g0 = (p + 7) / 8`, shifted by
`o = (p + 7) mod 8` bytes. -/
def template (s : Array SB) : Lane → List (BitVec 64)
  | .absorb a =>
    let mc := (List.range 17).map fun w => wordOf ((List.range 8).map fun i =>
      match sbAt s (136 * a + 8 * w + i) with | .c _ => 0xFF | _ => 0)
    let t := (List.range 17).map fun w => wordOf ((List.range 8).map fun i =>
      match sbAt s (136 * a + 8 * w + i) with | .c b => b | _ => 0)
    [0#64, BitVec.ofNat 64 (17 * a / 2), if a % 2 = 1 then onesW else 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ++
      mc ++ t
  | .refill a p =>
    let pos := p - 136 * a
    let g0 := (p + 7) / 8
    let am := (List.range 17).map fun w => wordOf ((List.range 8).map fun i =>
      if 8 * w + i < pos then 0xFF else 0)
    let bm := (List.range 17).map fun w => wordOf ((List.range 8).map fun i =>
      let j := 8 * w + i
      (if j = pos then (0x1C : UInt8) else 0) ^^^ (if j = 135 then (0x80 : UInt8) else 0))
    let o := (p + 7) % 8
    let bit (k : Nat) : BitVec 64 := if (o >>> k) % 2 = 1 then onesW else 0#64
    [onesW, BitVec.ofNat 64 (17 * a / 2), if a % 2 = 1 then onesW else 0#64, BitVec.ofNat 64 (g0 / 2),
      if g0 % 2 = 1 then onesW else 0#64, bit 0, bit 1, bit 2] ++ am ++ bm

/-- The template hash: a sponge over the permutation, three blocks of 17 words (the last
zero-padded), the first 4 words of the state after the third. -/
def tmplHash (ws : List (BitVec 64)) : List (BitVec 64) :=
  let absorb (st : KeccakState) (blk : List (BitVec 64)) : KeccakState :=
    keccakP12 ((List.range 17).foldl (fun st i => xorLaneKs st i (blk.getD i 0#64).toNat.toUInt64) st)
  let st := absorb (absorb (absorb {} (ws.take 17)) ((ws.drop 17).take 17)) (ws.drop 34)
  (List.range 4).map fun i => BitVec.ofNat 64 (getLaneKs st i).toNat

/-- The hash chain: `h_L = 0`, `h_u = H(template_u ‖ h_{u+1})`; per lane its template words
followed by `h_{u+1}` (the 46 words the lane reads), and `h_0`. -/
def hashChain (tmpls : List (List (BitVec 64))) : List (List (BitVec 64)) × List (BitVec 64) :=
  tmpls.foldr (fun t (acc : List (List (BitVec 64)) × List (BitVec 64)) =>
    let blk := t ++ acc.2
    (blk :: acc.1, tmplHash blk)) ([], [0#64, 0#64, 0#64, 0#64])

/-- Everything the program and its advice need for one row. -/
structure TxPlan where
  stream : Array SB
  refills : List Nat
  lanes : List Lane
  chals : List Chal
  /-- Per lane, the 46 template words it reads. -/
  blocks : List (List (BitVec 64))
  h0 : List (BitVec 64)
  /-- Arena words reserved for `S` (even): the templates start at cell `sWords / 2`. -/
  sWords : Nat

def txPlan (r : Row) (proto : List UInt8) (nClaims : Nat) : TxPlan :=
  let (evs, chals) := txEvents r proto nClaims
  let (s, refills) := txStream evs
  let sa := s.toArray
  let lanes := txLanes s.length refills
  let (blocks, h0) := hashChain (lanes.map (template sa))
  let sw := (s.length / 8 + 24 + 1) / 2 * 2
  ⟨sa, refills, lanes, chals, blocks, h0, sw⟩

/-! ## 3. The program -/

/-- Which of the lane's three checks the program makes (all of them; the tests switch one off to
show that a refusal is that check's). -/
structure TxChecks where
  hash : Bool := true
  consts : Bool := true
  block : Bool := true
  deriving DecidableEq, Repr

/-- The chain's lane (region `1`): `L` lanes, the templates at arena cell `baseT`. Carried: the
sponge (25), the last squeezed block (17), `h_u` (4). -/
def txSrc (L baseT : Nat) (ck : TxChecks := {}) : SemSrc := SP.regionC 1 "binpcs_transcript" 1 46 do
  let one ← SP.const 1#64
  let selfId ← SP.const 1#64
  let u ← SP.arg0
  let n ← SP.arg1
  let st ← (List.range 25).mapM SP.carryIn
  let e ← (List.range 17).mapM fun i => SP.carryIn (25 + i)
  let h ← (List.range 4).mapM fun i => SP.carryIn (42 + i)
  -- the template: 23 cells at `baseT + 23 u`
  let u16 ← SP.shl u 4
  let u4 ← SP.shl u 2
  let u2 ← SP.shl u 1
  let a1 ← SP.add u16 u4
  let a2 ← SP.add a1 u2
  let a3 ← SP.add a2 u
  let tbase ← SP.addK a3 (BitVec.ofNat 64 baseT)
  let tcells ← (List.range 23).mapM fun i => do
    let ad ← SP.addK tbase (BitVec.ofNat 64 i)
    SP.consRead one ad
  let tw := tcells.flatMap fun (x, y) => [x, y]
  let z ← SP.const 0#64
  -- the template hash
  let s1 ← SP.perm ((tw.take 17) ++ List.replicate 8 z)
  let blk2 ← (List.range 17).mapM fun i => SP.xor (s1.getD i z) (tw.getD (17 + i) z)
  let s2 ← SP.perm (blk2 ++ s1.drop 17)
  let blk3 ← (List.range 12).mapM fun i => SP.xor (s2.getD i z) (tw.getD (34 + i) z)
  let s3 ← SP.perm (blk3 ++ s2.drop 12)
  let hd ← (List.range 4).mapM fun i => SP.xor (s3.getD i z) (h.getD i z)
  let hacc ← hd.foldlM (fun a d => SP.or a d) z
  let badH ← SP.neZero hacc
  let mode := tw.getD 0 z
  let cellA := tw.getD 1 z
  let parA := tw.getD 2 z
  let cellB := tw.getD 3 z
  let parB := tw.getD 4 z
  let ob := (tw.drop 5).take 3
  let am := (tw.drop 8).take 17
  let bm := (tw.drop 25).take 17
  -- the chunk
  let ccells ← (List.range 9).mapM fun i => do
    let ad ← SP.addK cellA (BitVec.ofNat 64 i)
    SP.consRead one ad
  let cw := ccells.flatMap fun (x, y) => [x, y]
  let c ← (List.range 17).mapM fun w => SP.mux parA (cw.getD (w + 1) z) (cw.getD w z)
  let v ← (List.range 17).mapM fun w => do
    let x ← SP.and (c.getD w z) (am.getD w z)
    SP.xor x (bm.getD w z)
  let vacc ← v.foldlM (fun a d => SP.or a d) z
  let vnz ← SP.neZero vacc
  let nmode ← SP.not mode
  let badV ← SP.and vnz nmode
  -- the permutation: `st ^ C` (absorb) or `st ^ V` (refill)
  let inp ← (List.range 25).mapM fun w =>
    if w < 17 then do
      let x ← SP.mux mode (v.getD w z) (c.getD w z)
      SP.xor (st.getD w z) x
    else pure (st.getD w z)
  let o ← SP.perm inp
  -- a refill: the squeezed block is in `S` at word `g0`, shifted by `o` bytes
  let bcells ← (List.range 10).mapM fun i => do
    let ad ← SP.addK cellB (BitVec.ofNat 64 i)
    SP.consRead mode ad
  let bw := bcells.flatMap fun (x, y) => [x, y]
  let sb ← (List.range 18).mapM fun j => SP.mux parB (bw.getD (j + 1) z) (bw.getD j z)
  -- `(hi, lo)` of `x · 2^(8 o)`: three conditional shifts of the 128-bit pair by 8, 16, 32 bits
  let shift128 (x : Nat) : SP (Nat × Nat) := do
    let mut hi := z
    let mut lo := x
    for k in [0, 1, 2] do
      let s : UInt8 := (8 * 2 ^ k).toUInt8
      let hs ← SP.shl hi s
      let ls ← SP.shr lo (64 - s)
      let hn ← SP.xor hs ls
      let ln ← SP.shl lo s
      hi ← SP.mux (ob.getD k z) hn hi
      lo ← SP.mux (ob.getD k z) ln lo
    return (hi, lo)
  let prods ← (List.range 17).mapM fun j => do
    let (hi, lo) ← shift128 (o.getD j z)
    return (lo, hi)
  let wv ← (List.range 18).mapM fun j =>
    if j = 0 then pure (prods.getD 0 (z, z)).1
    else if j = 17 then pure (prods.getD 16 (z, z)).2
    else SP.xor (prods.getD j (z, z)).1 (prods.getD (j - 1) (z, z)).2
  let ones ← SP.const onesW
  let (_, mask0) ← shift128 ones
  let m1 ← SP.not mask0
  let diffs ← (List.range 18).mapM fun j => do
    let x ← SP.xor (sb.getD j z) (wv.getD j z)
    if j = 0 then SP.and x mask0 else if j = 17 then SP.and x m1 else pure x
  let dacc ← diffs.foldlM (fun a d => SP.or a d) z
  let dnz ← SP.neZero dacc
  let badB ← SP.and dnz mode
  let bad1 ← SP.or (if ck.hash then badH else z) (if ck.consts then badV else z)
  let bad ← SP.or bad1 (if ck.block then badB else z)
  SP.trapIf bad
  -- the next lane
  let st' ← (List.range 25).mapM fun w => SP.mux mode (st.getD w z) (o.getD w z)
  let e' ← (List.range 17).mapM fun w => SP.mux mode (o.getD w z) (e.getD w z)
  let h' := (tw.drop 42).take 4
  let u1 ← SP.addK u 1#64
  let lc ← SP.const (BitVec.ofNat 64 L)
  let more ← SP.ltu u1 lc
  let r ← SP.callNext more selfId u1 n (st' ++ e' ++ h')
  SP.mux more r u

/-- The entry (region `0`): runs the chain from the zero sponge with `h_0`, returns its answer. -/
def txEntrySrc (L : Nat) (h0 : List (BitVec 64)) : SemSrc := SP.region 0 "binpcs_transcript_entry" 1 do
  let one ← SP.const 1#64
  let txId ← SP.const 1#64
  let z ← SP.const 0#64
  let lc ← SP.const (BitVec.ofNat 64 L)
  let hs ← h0.mapM SP.const
  SP.callC one txId z lc (List.replicate 42 z ++ hs)

def txBook (name : String) (p : TxPlan) (ck : TxChecks := {}) : SemBook :=
  { name, hashKind := .turboShake12, rootMode := .retWord,
    srcs := [txEntrySrc p.lanes.length p.h0, txSrc p.lanes.length (p.sWords / 2) ck] }

/-! ## 4. Artifacts -/

def pushU64 (ba : ByteArray) (x : BitVec 64) : ByteArray :=
  (List.range 8).foldl (fun ba i => ba.push ((x.toNat >>> (8 * i)) % 256).toUInt8) ba

/-- The advice the program reads besides `S`: `sWords`, the lane count, then per lane its 46
template words; then the challenges `(refill, word, n)` and, per refill, its lane. -/
def encodeTxPlan (p : TxPlan) : ByteArray :=
  let ba := pushU64 ByteArray.empty (BitVec.ofNat 64 p.sWords)
  let ba := pushU64 ba (BitVec.ofNat 64 p.lanes.length)
  let ba := p.blocks.foldl (fun ba b => b.foldl pushU64 ba) ba
  let ba := pushU64 ba (BitVec.ofNat 64 p.chals.length)
  let ba := p.chals.foldl (fun ba c =>
    pushU64 (pushU64 (pushU64 ba (BitVec.ofNat 64 c.refill)) (BitVec.ofNat 64 c.word)) (BitVec.ofNat 64 c.n)) ba
  let rl := (p.lanes.zip (List.range p.lanes.length)).filterMap fun (l, i) =>
    match l with | .refill .. => some i | _ => none
  let ba := pushU64 ba (BitVec.ofNat 64 rl.length)
  rl.foldl (fun ba i => pushU64 ba (BitVec.ofNat 64 i)) ba

/-- The plan-table row of `bitVars` bits at `target`. -/
def shippedRow (bitVars : Nat) (t : Dsig.ConcreteSecurity.BinPcsPlan.Target) : Option Row :=
  Dsig.ConcreteSecurity.BinPcsPlan.shippedRows.find? fun r => r.bitVars == bitVars && r.target == t

/-- The known-answer shapes: name, row, claims. -/
def txShapes : List (String × Nat × Dsig.ConcreteSecurity.BinPcsPlan.Target × Nat) :=
  [("c13", 13, .classical128, 1), ("c17", 17, .classical128, 3), ("c22", 22, .classical128, 2)]

def emitTxArtifacts (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  for (name, bits, t, nc) in txShapes do
    match shippedRow bits t with
    | none => throw (IO.userError s!"no row {name}")
    | some r =>
      let p := txPlan r (lbl s!"binpcs-kat/{name}") nc
      let book := txBook s!"tx_{name}" p
      IO.FS.writeBinFile s!"{outDir}/tx_{name}.sembook" (encodeSemBook book)
      IO.FS.writeBinFile s!"{outDir}/tx_{name}.txplan" (encodeTxPlan p)
      if name == "c13" then
        for (tag, ck) in [("noh", ({ hash := false } : TxChecks)), ("nov", { consts := false }),
            ("nob", { block := false })] do
          IO.FS.writeBinFile s!"{outDir}/tx_{name}_{tag}.sembook" (encodeSemBook (txBook s!"tx_{name}_{tag}" p ck))
      IO.println s!"TX {name}: stream {p.stream.size} B, refills {p.refills.length}, lanes {p.lanes.length}, challenges {p.chals.length}"
      for rg in book.regions do
        IO.println s!"  region {rg.src.name}: words={rg.circuit.numWords}, andRows={rg.circuit.andRows.length}, mulRows={rg.circuit.mulRows.length}, effects={rg.effects.length}"

end PanZk.Zkvm.SemVmTranscript
