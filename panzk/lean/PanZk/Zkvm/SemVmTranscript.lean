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

The program `txBook` has three regions. The entry calls the head of region `1`, a chain of lanes
(adjacent calls, `SP.callNext`) carrying the sponge's 25 words and the last squeezed block's 17
words (the challenges), and then the head of region `2`, the query list's chain. Lane `u` of the
transcript:

* reads its 95-word template, row `u` of a public table of the program (`SP.tread`, keyed by `u`
  at the lane's own row): nothing commits it, the verifier knows it;
* reads its chunk of `S` from the arena (`S` is advice: the prover writes the stream) and forms
  `V = (C & A) ^ B`. An absorb lane's `A, B` are the chunk's constant mask and constants, so
  `V = 0` says every label and length byte is the protocol's; it permutes `st ^ C`. A refill lane's
  `A, B` are the prefix mask below the refill's position and the padding, so it permutes the copy
  `st ^ V`, keeps `st`, and checks that `S` holds the squeezed block where the duplex absorbs it
  (byte offset `p + 7`: the block's words shifted by `(p + 7) mod 8` bytes, three conditional
  shifts on the template's bits of it);
* checks its block's challenges: the grinding word's low `pow_bits` bits are zero (the model's
  `pow` refusal), and each query word reduced to its bits is the arena's `q_i`.

Region `2` checks that the arena's `s_0 < .. < s_(K-1)` is exactly the set of the `q_i`: the
sorted, deduplicated query list the query phase reads (`qSrc`).

What binds each part of `S`: the labels and lengths by the templates (absorb lanes), each
squeezed block by the refill lane that squeezes it, and the data bytes by being absorbed: they are
the proof, and every later challenge is a function of them. -/

namespace PanZk.Zkvm.SemVmTranscript

open PanZk.Zkvm.SemVmRegionsEmit
open Dsig.Spine.BinPcsVerify (lbl le64 descriptor)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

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

/-- Where the opening's transcript starts: a fresh transcript on a protocol label, or a sponge
that has already absorbed the rest of a proof (the opening inside a `sem_vm` proof), at byte `pos`
of its rate. A resumed stream starts with `pos` zero bytes: absorbing them leaves the sponge as it
is, and the stream's 136-byte chunks stay the duplex's blocks. The sponge itself is an input of the
program, part of its statement. -/
inductive TxStart where
  | fresh (proto : List UInt8)
  | resume (pos : Nat)
  deriving Repr

/-- The events of `coins` for row `r`, start `start` and `nClaims` claims (points of
`r.bitVars` coordinates, a final polynomial of `2^finalVars + 1` coefficients), with the
challenges each refill serves. The buffer state is `(refills so far, words left in the block)`: an
absorb empties the buffer, so a resumed transcript starts with an empty one too. -/
def txEvents (r : Row) (start : TxStart) (nClaims : Nat) : List Ev × List Chal :=
  let head : List Ev := match start with
    | .fresh proto => [absC "dsig-v2/bin-transcript" proto]
    | .resume pos => [.abs (List.replicate pos (.c 0))]
  let open_ : List Ev :=
    head ++ [absC "binpcs/params" (descriptor r), absD "binpcs/root0" 50,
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

/-- The arena past the stream: the sampled query words `q_i` (from word `qW`, with 17 zero words
before and after, so a block's 17 words read them at any offset), then pair cells: `(p_i, 0)` at
`pCell + i` (the position of `q_i` in the sorted list), `(s_j, r_j)` at `sCell + j` (the sorted,
deduplicated list and, per entry, an index `i` with `q_i = s_j`), and `(K, 0)` at `kCell` (its
length). All of it is advice; the program checks it. -/
structure TxArena where
  sWords : Nat
  qW : Nat
  pCell : Nat
  sCell : Nat
  kCell : Nat
  deriving Repr

def txArena (streamLen nq : Nat) : TxArena :=
  let sw := (streamLen / 8 + 24 + 1) / 2 * 2
  let qW := sw + 18
  let pCell := (qW + nq + 18 + 1) / 2
  let sCell := pCell + nq
  ⟨sw, qW, pCell, sCell, sCell + nq + 1⟩

/-- The challenges that are words of refill `k`'s block: the grinding word's position, and each
query's position and index (its order among the queries). -/
def blockWords (chals : List Chal) (k : Nat) : Option Nat × List (Nat × Nat) :=
  let qs := (chals.filter (·.name == "query")).zip (List.range chals.length)
  ((chals.find? fun c => c.name == "pow" && c.refill == k).map (·.word),
    (qs.filter fun (c, _) => c.refill == k).map fun (c, i) => (c.word, i))

/-- The 95 template words of a lane, its row of the program's public table: `mode, cellA, parA,
cellB, parB`, the three bits of `o` as masks, `A[17]`, `B[17]`; then for a refill's block the
masks of its challenge checks: `M1[17]` (a query word's bits), `SEL[17]` (all ones at a query
word), `M0[17]` (the grinding word's bits that must be zero), and `qcell, qpar`, the cell and
parity of the query words the block's word `0` is checked against.
`S` starts at arena cell `0`; chunk `a` is words `17a ..`, so its first cell is `17a / 2` and its
parity `a mod 2`; a refill's block starts at word `g0 = (p + 7) / 8`, shifted by
`o = (p + 7) mod 8` bytes. -/
def template (s : Array SB) (ar : TxArena) (bitsMask powMask : BitVec 64) (chals : List Chal) :
    Lane × Option Nat → List (BitVec 64)
  | (.absorb a, _) =>
    let mc := (List.range 17).map fun w => wordOf ((List.range 8).map fun i =>
      match sbAt s (136 * a + 8 * w + i) with | .c _ => 0xFF | _ => 0)
    let t := (List.range 17).map fun w => wordOf ((List.range 8).map fun i =>
      match sbAt s (136 * a + 8 * w + i) with | .c b => b | _ => 0)
    [0#64, BitVec.ofNat 64 (17 * a / 2), if a % 2 = 1 then onesW else 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ++
      mc ++ t ++ List.replicate 53 0#64
  | (.refill a p, k) =>
    let pos := p - 136 * a
    let g0 := (p + 7) / 8
    let am := (List.range 17).map fun w => wordOf ((List.range 8).map fun i =>
      if 8 * w + i < pos then 0xFF else 0)
    let bm := (List.range 17).map fun w => wordOf ((List.range 8).map fun i =>
      let j := 8 * w + i
      (if j = pos then (0x1C : UInt8) else 0) ^^^ (if j = 135 then (0x80 : UInt8) else 0))
    let o := (p + 7) % 8
    let bit (k : Nat) : BitVec 64 := if (o >>> k) % 2 = 1 then onesW else 0#64
    let (pw, qs) := blockWords chals (k.getD 0)
    let isQ (w : Nat) : Bool := qs.any (·.1 == w)
    let m1 := (List.range 17).map fun w => if isQ w then bitsMask else 0#64
    let sel := (List.range 17).map fun w => if isQ w then onesW else 0#64
    let m0 := (List.range 17).map fun w => if pw == some w then powMask else 0#64
    -- the query word of block word `w` is `q_(i0 - w0 + w)`, at arena word `qW + i0 - w0 + w`
    let aw0 := match qs.head? with
      | some (w0, i0) => ar.qW + i0 - w0
      | none => ar.qW
    [onesW, BitVec.ofNat 64 (17 * a / 2), if a % 2 = 1 then onesW else 0#64, BitVec.ofNat 64 (g0 / 2),
      if g0 % 2 = 1 then onesW else 0#64, bit 0, bit 1, bit 2] ++ am ++ bm ++ m1 ++ sel ++ m0 ++
      [BitVec.ofNat 64 (aw0 / 2), if aw0 % 2 = 1 then onesW else 0#64]

/-- Everything the program and its advice need for one row. -/
structure TxPlan where
  stream : Array SB
  refills : List Nat
  lanes : List Lane
  chals : List Chal
  /-- Per lane, its template: the rows of the public table. -/
  table : List (List (BitVec 64))
  arena : TxArena
  /-- Query words reduced to `bits` bits; `0` queries when `bits = 0`. -/
  bits : Nat
  nq : Nat
  /-- The transcript resumes a sponge given as input (`TxStart.resume`). -/
  resume : Bool

/-- The refill index of each lane (`none` for an absorb lane). -/
def refillIdx (lanes : List Lane) : List (Lane × Option Nat) :=
  (lanes.foldl (fun (acc : Array (Lane × Option Nat) × Nat) l =>
    match l with
    | .refill .. => (acc.1.push (l, some acc.2), acc.2 + 1)
    | .absorb _ => (acc.1.push (l, none), acc.2)) (#[], 0)).1.toList

def txPlan (r : Row) (start : TxStart) (nClaims : Nat) : TxPlan :=
  let (evs, chals) := txEvents r start nClaims
  let (s, refills) := txStream evs
  let sa := s.toArray
  let lanes := txLanes s.length refills
  let bits := r.shape.d0 - r.folds.headD 0
  let nq := (chals.filter (·.name == "query")).length
  let ar := txArena s.length nq
  let tbl := (refillIdx lanes).map
    (template sa ar (BitVec.ofNat 64 (2 ^ bits - 1)) (BitVec.ofNat 64 (2 ^ r.powBits - 1)) chals)
  ⟨sa, refills, lanes, chals, tbl, ar, bits, nq, match start with | .resume _ => true | .fresh _ => false⟩

/-! ## 3. The program -/

/-- Which of the lane's checks the program makes (all of them; the tests switch one off to show
that a refusal is that check's). -/
structure TxChecks where
  consts : Bool := true
  block : Bool := true
  chal : Bool := true
  deriving DecidableEq, Repr

/-- The chain's lane (region `1`): `L` lanes, their templates the public table `tbl` (row `u`,
read at the lane's own row, keyed by `u`). Carried: the sponge (25), the last squeezed block
(17). -/
def txSrc (L : Nat) (tbl : List (List (BitVec 64))) (ck : TxChecks := {}) : SemSrc :=
    SP.regionC 1 "binpcs_transcript" 1 42 do
  let one ← SP.const 1#64
  let selfId ← SP.const 1#64
  let u ← SP.arg0
  let n ← SP.arg1
  let st ← (List.range 25).mapM SP.carryIn
  let e ← (List.range 17).mapM fun i => SP.carryIn (25 + i)
  let z ← SP.const 0#64
  -- the template: row `u` of the table
  let tw ← SP.tread one u tbl (.shift 0) 95
  let mode := tw.getD 0 z
  let cellA := tw.getD 1 z
  let parA := tw.getD 2 z
  let cellB := tw.getD 3 z
  let parB := tw.getD 4 z
  let ob := (tw.drop 5).take 3
  let am := (tw.drop 8).take 17
  let bm := (tw.drop 25).take 17
  let m1 := (tw.drop 42).take 17
  let sel := (tw.drop 59).take 17
  let m0 := (tw.drop 76).take 17
  let qcell := tw.getD 93 z
  let qpar := tw.getD 94 z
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
  let m1n ← SP.not mask0
  let diffs ← (List.range 18).mapM fun j => do
    let x ← SP.xor (sb.getD j z) (wv.getD j z)
    if j = 0 then SP.and x mask0 else if j = 17 then SP.and x m1n else pure x
  let dacc ← diffs.foldlM (fun a d => SP.or a d) z
  let dnz ← SP.neZero dacc
  let badB ← SP.and dnz mode
  -- the block's challenges: each query word, reduced to its bits, is the arena's `q_i`; the
  -- grinding word's low bits are zero
  let qcells ← (List.range 9).mapM fun i => do
    let ad ← SP.addK qcell (BitVec.ofNat 64 i)
    SP.consRead mode ad
  let qw := qcells.flatMap fun (x, y) => [x, y]
  let cdiffs ← (List.range 17).mapM fun w => do
    let q ← SP.mux qpar (qw.getD (w + 1) z) (qw.getD w z)
    let ow := o.getD w z
    let x ← SP.and ow (m1.getD w z)
    let y ← SP.xor x q
    let d ← SP.and y (sel.getD w z)
    let pz ← SP.and ow (m0.getD w z)
    SP.or d pz
  let cacc ← cdiffs.foldlM (fun a d => SP.or a d) z
  let cnz ← SP.neZero cacc
  let badC ← SP.and cnz mode
  let bad1 ← SP.or (if ck.chal then badC else z) (if ck.consts then badV else z)
  let bad ← SP.or bad1 (if ck.block then badB else z)
  SP.trapIf bad
  -- the next lane
  let st' ← (List.range 25).mapM fun w => SP.mux mode (st.getD w z) (o.getD w z)
  let e' ← (List.range 17).mapM fun w => SP.mux mode (o.getD w z) (e.getD w z)
  let u1 ← SP.addK u 1#64
  let lc ← SP.const (BitVec.ofNat 64 L)
  let more ← SP.ltu u1 lc
  let r ← SP.callNext more selfId u1 n (st' ++ e')
  SP.mux more r u

/-- Word `i` of the arena from word `base` on: its cell and parity. -/
def readWord (en base i : Nat) : SP Nat := do
  let a ← SP.addK i (BitVec.ofNat 64 base)
  let c ← SP.shr a 1
  let (x, y) ← SP.consRead en c
  -- `mux` selects on bit 0 of the address: the cell's second word at an odd address
  SP.mux a y x

/-- The query list's lane (region `2`), lane `i` of `Q`, `K = arg1`: `q_i` is `s_(p_i)` with
`p_i < K`; for `i < K`, `s_i < s_(i+1)` (when `i + 1 < K`) and `s_i = q_(r_i)` with `r_i < Q`. With
`K ≤ Q` (the entry's check), every `s_j` is checked, so `s_0 < .. < s_(K-1)` is exactly the set of the sampled `q`: the sorted, deduplicated
query list the query phase reads. -/
def qSrc (ar : TxArena) (nq : Nat) : SemSrc := SP.region 2 "binpcs_queries" 1 do
  let one ← SP.const 1#64
  let selfId ← SP.const 2#64
  let i ← SP.arg0
  let k ← SP.arg1
  let qc ← SP.const (BitVec.ofNat 64 nq)
  let qi ← readWord one ar.qW i
  let pa ← SP.addK i (BitVec.ofNat 64 ar.pCell)
  let (p, _) ← SP.consRead one pa
  let sa ← SP.addK p (BitVec.ofNat 64 ar.sCell)
  let (sp, _) ← SP.consRead one sa
  let e1 ← SP.eq sp qi
  let b1 ← SP.not e1
  let l1 ← SP.ltu p k
  let b2 ← SP.not l1
  let inK ← SP.ltu i k
  let sia ← SP.addK i (BitVec.ofNat 64 ar.sCell)
  let (si, ri) ← SP.consRead inK sia
  let i1 ← SP.addK i 1#64
  let nx ← SP.ltu i1 k
  let sia1 ← SP.addK sia 1#64
  let (si1, _) ← SP.consRead nx sia1
  let lt ← SP.ltu si si1
  let nlt ← SP.not lt
  let b3 ← SP.and nx nlt
  let qr ← readWord inK ar.qW ri
  let e2 ← SP.eq qr si
  let ne2 ← SP.not e2
  let lr ← SP.ltu ri qc
  let nlr ← SP.not lr
  let b4a ← SP.or ne2 nlr
  let b4 ← SP.and inK b4a
  let b12 ← SP.or b1 b2
  let b34 ← SP.or b3 b4
  let bad ← SP.or b12 b34
  SP.trapIf bad
  let more ← SP.ltu i1 qc
  let r ← SP.callNext more selfId i1 k
  SP.mux more r i

/-- The entry (region `0`): runs the transcript chain from its sponge (the zero sponge; for a
resumed transcript the 25 words at arena cells `sp ..`, which the rest of the verifier puts in its
statement), then, with `K ≤ Q`, the query list's chain on its length `K` (the arena's `kCell`), then
`more sp K r` on the sponge's words, `K` and the transcript's answer `r` (the rest of the verifier,
`SemVmQueryPhase`, which returns the statement's cell; for the transcript alone `r` itself), and
returns what `more` returns. -/
def txEntrySrc (L : Nat) (ar : TxArena) (nq : Nat) (sp : Option Nat := none)
    (more : List Nat → Nat → Nat → SP Nat := fun _ _ r => pure r) : SemSrc :=
    SP.region 0 "binpcs_transcript_entry" 1 do
  let one ← SP.const 1#64
  let txId ← SP.const 1#64
  let qId ← SP.const 2#64
  let z ← SP.const 0#64
  let lc ← SP.const (BitVec.ofNat 64 L)
  let st ← match sp with
    | none => pure []
    | some c => do
      let sc ← SP.const (BitVec.ofNat 64 c)
      let mut ws : List Nat := []
      for i in List.range 13 do
        let ad ← if i = 0 then pure sc else SP.addK sc (BitVec.ofNat 64 i)
        let (x, y) ← SP.consRead one ad
        ws := ws ++ [x, y]
      pure (ws.take 25)
  let r ← SP.callC one txId z lc (if st.isEmpty then List.replicate 42 z else st ++ List.replicate 17 z)
  if nq = 0 then return r else
  let kc ← SP.const (BitVec.ofNat 64 ar.kCell)
  let (k, _) ← SP.consRead one kc
  let qc ← SP.const (BitVec.ofNat 64 nq)
  let kq ← SP.ltu qc k
  SP.trapIf kq
  let _ ← SP.callC one qId z k []
  more st k r

/-- The transcript alone, for a fresh plan (a resumed one needs its sponge from a statement: the
whole verifier, `SemVmQueryPhase.vpBook`). -/
def txBook (name : String) (p : TxPlan) (ck : TxChecks := {}) : SemBook :=
  { name, hashKind := .turboShake12, rootMode := .retWord,
    srcs := [txEntrySrc p.lanes.length p.arena p.nq, txSrc p.lanes.length p.table ck] ++
      (if p.nq = 0 then [] else [qSrc p.arena p.nq]) }

/-! ## 4. Artifacts -/

def pushU64 (ba : ByteArray) (x : BitVec 64) : ByteArray :=
  (List.range 8).foldl (fun ba i => ba.push ((x.toNat >>> (8 * i)) % 256).toUInt8) ba

/-- What the advice needs besides `S`: the arena layout (`sWords, qW, pCell, sCell, kCell`),
`bits`, the query count, the lane count and the table's width, then per lane its template words;
then the challenges `(refill, word, n)` and, per refill, its lane. -/
def encodeTxPlan (p : TxPlan) : ByteArray :=
  let ba := [p.arena.sWords, p.arena.qW, p.arena.pCell, p.arena.sCell, p.arena.kCell, p.bits, p.nq,
    p.lanes.length, 95].foldl (fun ba x => pushU64 ba (BitVec.ofNat 64 x)) ByteArray.empty
  let ba := p.table.foldl (fun ba b => b.foldl pushU64 ba) ba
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
  [("c13", 13, .classical128, 1), ("c17", 17, .classical128, 3), ("c22", 22, .classical128, 2),
    ("c16", 16, .classical128, 1), ("offcode0", 16, .classical128, 1), ("offcode33", 16, .classical128, 1),
    ("q13", 13, .qrom128, 2), ("q17", 17, .qrom128, 1), ("q18", 18, .qrom128, 1)]

def emitTxArtifacts (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  for (name, bits, t, nc) in txShapes do
    match shippedRow bits t with
    | none => throw (IO.userError s!"no row {name}")
    | some r =>
      let p := txPlan r (.fresh (lbl s!"binpcs-kat/{name}")) nc
      let book := txBook s!"tx_{name}" p
      IO.FS.writeBinFile s!"{outDir}/tx_{name}.sembook" (encodeSemBook book)
      IO.FS.writeBinFile s!"{outDir}/tx_{name}.txplan" (encodeTxPlan p)
      if name == "c17" then
        IO.FS.writeBinFile s!"{outDir}/tx_{name}_noc.sembook" (encodeSemBook (txBook s!"tx_{name}_noc" p { chal := false }))
      if name == "c13" then
        for (tag, ck) in [("nov", ({ consts := false } : TxChecks)), ("nob", { block := false }),
            ("noc", { chal := false })] do
          IO.FS.writeBinFile s!"{outDir}/tx_{name}_{tag}.sembook" (encodeSemBook (txBook s!"tx_{name}_{tag}" p ck))
      IO.println s!"TX {name}: stream {p.stream.size} B, refills {p.refills.length}, lanes {p.lanes.length}, challenges {p.chals.length}, queries {p.nq}"
      for rg in book.regions do
        IO.println s!"  region {rg.src.name}: words={rg.circuit.numWords}, andRows={rg.circuit.andRows.length}, mulRows={rg.circuit.mulRows.length}, effects={rg.effects.length}"

/-! ## 5. The duplex, word by word

The model absorbs a byte at a time (`absorbByteList`); the program xors a chunk's 17 words into
the rate and permutes. `absorb_block` and `refill_copy` say these agree: a whole block absorbed
from its start is `keccakP12` of the sponge with the block's words xored in, and the copy a refill
permutes is `keccakP12` of the sponge before the block with the words of the bytes absorbed so far
in it and of the padding xored in. Word `j` is `placed bs 0 j`, the xor of bytes `8j .. 8j + 7`
each shifted to its place, the little-endian word the arena holds.

What is not proved here, and is the rest of "an accepting run computes `coins`": that a lane of
`txSrc` computes these words from its template and its arena reads (`V = (C & A) ^ B`, the block
check's shifts), a statement about `evalSrc` of the compiled lane; and that `txEvents` and
`txStream` lay the bytes out in the order `coins` absorbs them. -/

open Dsig.Emit (KeccakState keccakP12 xorLaneKs getLaneKs xorByteKs absorbByteList keccakRate)

theorem ks_ext (s t : KeccakState) (h : ∀ j < 25, getLaneKs s j = getLaneKs t j) : s = t := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h11 := h 11 (by decide)
  have h12 := h 12 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h15 := h 15 (by decide)
  have h16 := h 16 (by decide)
  have h17 := h 17 (by decide)
  have h18 := h 18 (by decide)
  have h19 := h 19 (by decide)
  have h20 := h 20 (by decide)
  have h21 := h 21 (by decide)
  have h22 := h 22 (by decide)
  have h23 := h 23 (by decide)
  have h24 := h 24 (by decide)
  cases s; cases t
  simp only [getLaneKs] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24]

theorem getLane_xorLane (s : KeccakState) (i j : Nat) (v : UInt64) (hi : i < 25) (hj : j < 25) :
    getLaneKs (xorLaneKs s i v) j = if i = j then getLaneKs s j ^^^ v else getLaneKs s j := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  all_goals obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 := by omega
  all_goals simp [xorLaneKs, getLaneKs]


/-- Lane `j` of the bytes `bs` placed from byte `p` on: the xor of the bytes that land in it, each
shifted to its place in the lane. -/
def placed : List UInt8 → Nat → Nat → UInt64
  | [], _, _ => 0
  | b :: bs, p, j => (if p / 8 = j then b.toUInt64 <<< ((p % 8) * 8).toUInt64 else 0) ^^^ placed bs (p + 1) j

/-- The sponge with the bytes `bs` xored in from byte `p` on, one at a time. -/
def xorBytesFrom : List UInt8 → KeccakState → Nat → KeccakState
  | [], st, _ => st
  | b :: bs, st, p => xorBytesFrom bs (xorByteKs st p b) (p + 1)

theorem lane_xorBytesFrom (bs : List UInt8) : ∀ (st : KeccakState) (p : Nat), p + bs.length ≤ 200 →
    ∀ j < 25, getLaneKs (xorBytesFrom bs st p) j = getLaneKs st j ^^^ placed bs p j := by
  induction bs with
  | nil => intro st p _ j _; simp [xorBytesFrom, placed]
  | cons b bs ih =>
    intro st p hp j hj
    simp only [List.length_cons] at hp
    rw [xorBytesFrom, ih _ _ (by omega) j hj, xorByteKs, getLane_xorLane _ _ _ _ (by omega) hj, placed]
    by_cases h : p / 8 = j
    · simp only [h, ↓reduceIte, UInt64.xor_assoc]
    · simp only [h, ↓reduceIte, UInt64.zero_xor]

/-- **No permutation inside a block**: absorbing bytes that do not fill the block xors them in. -/
theorem absorb_noperm (bs : List UInt8) : ∀ (st : KeccakState) (p : Nat), p + bs.length < keccakRate →
    absorbByteList bs st p = (xorBytesFrom bs st p, p + bs.length) := by
  induction bs with
  | nil => intro st p _; simp [absorbByteList, xorBytesFrom]
  | cons b bs ih =>
    intro st p hp
    simp only [List.length_cons] at hp
    have hne : (p + 1 == keccakRate) = false := by simp [keccakRate] at hp ⊢; omega
    simp only [absorbByteList, hne, Bool.false_eq_true, ↓reduceIte, xorBytesFrom]
    rw [ih _ _ (by omega)]
    simp only [List.length_cons, Prod.mk.injEq, true_and]; omega

theorem absorb_append (xs ys : List UInt8) (st : KeccakState) (p : Nat) (h : p + xs.length < keccakRate) :
    absorbByteList (xs ++ ys) st p = absorbByteList ys (xorBytesFrom xs st p) (p + xs.length) := by
  induction xs generalizing st p with
  | nil => simp [xorBytesFrom]
  | cons b xs ih =>
    simp only [List.length_cons] at h
    have hne : (p + 1 == keccakRate) = false := by simp [keccakRate] at h ⊢; omega
    simp only [List.cons_append, absorbByteList, hne, Bool.false_eq_true, ↓reduceIte, xorBytesFrom]
    rw [ih _ _ (by omega)]
    simp only [List.length_cons]; congr 1; omega

theorem xorBytesFrom_append (xs ys : List UInt8) (st : KeccakState) (p : Nat) :
    xorBytesFrom (xs ++ ys) st p = xorBytesFrom ys (xorBytesFrom xs st p) (p + xs.length) := by
  induction xs generalizing st p with
  | nil => simp [xorBytesFrom]
  | cons b xs ih =>
    simp only [List.cons_append, xorBytesFrom, ih, List.length_cons]; congr 1; omega

/-- The sponge with the words `ws` xored into lanes `0 .. 16` (the rate). -/
def xorWords (st : KeccakState) (ws : Nat → UInt64) : KeccakState :=
  (List.range 17).foldl (fun s i => xorLaneKs s i (ws i)) st

theorem lane_xorWords_go (ws : Nat → UInt64) (j : Nat) (hj : j < 25) :
    ∀ (n : Nat) (st : KeccakState), n ≤ 17 → getLaneKs ((List.range n).foldl (fun s i => xorLaneKs s i (ws i)) st) j =
      getLaneKs st j ^^^ (if j < n then ws j else 0)
  | 0, st, _ => by simp
  | n + 1, st, hn => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      getLane_xorLane _ _ _ _ (by omega) hj, lane_xorWords_go ws j hj n st (by omega)]
    by_cases h : n = j
    · subst h; simp
    · have : (j < n + 1) = (j < n) := by apply propext; omega
      simp only [h, ↓reduceIte, this]

theorem lane_xorWords (st : KeccakState) (ws : Nat → UInt64) (j : Nat) (hj : j < 25) :
    getLaneKs (xorWords st ws) j = getLaneKs st j ^^^ (if j < 17 then ws j else 0) :=
  lane_xorWords_go ws j hj 17 st (by omega)

theorem placed_high (bs : List UInt8) : ∀ (p j : Nat), p + bs.length ≤ 8 * j → placed bs p j = 0 := by
  induction bs with
  | nil => intro _ _ _; rfl
  | cons b bs ih =>
    intro p j h
    simp only [List.length_cons] at h
    have : ¬ p / 8 = j := by omega
    simp only [placed, this, ↓reduceIte, UInt64.zero_xor]
    exact ih _ _ (by omega)

/-- **The duplex, a block at a time.** Absorbing a whole block of 136 bytes from the block's start
is the permutation of the sponge with the block's 17 words xored into the rate, word `j` the xor of
bytes `8j .. 8j + 7` each shifted to its place (`placed`): what an absorb lane of the transcript
program computes from its chunk's words. -/
theorem absorb_block (bs : List UInt8) (st : KeccakState) (h : bs.length = keccakRate) :
    absorbByteList bs st 0 = (keccakP12 (xorWords st (placed bs 0)), 0) := by
  obtain ⟨init, b, rfl⟩ : ∃ init b, bs = init ++ [b] := by
    rcases List.eq_nil_or_concat bs with h0 | ⟨L, b, hb⟩
    · subst h0; simp [keccakRate] at h
    · exact ⟨L, b, by simpa using hb⟩
  simp only [List.length_append, List.length_singleton, keccakRate] at h
  rw [absorb_append _ _ _ _ (by simp [keccakRate]; omega)]
  have hl : 0 + init.length = keccakRate - 1 := by simp [keccakRate]; omega
  simp only [hl, absorbByteList, keccakRate]
  simp only [show (136 - 1 + 1 == 136) = true from rfl, ↓reduceIte, Prod.mk.injEq, and_true]
  apply congrArg keccakP12
  apply ks_ext
  intro j hj
  have hx := xorBytesFrom_append init [b] st 0
  simp only [xorBytesFrom] at hx
  rw [show 0 + init.length = 135 by omega] at hx
  rw [show (136 - 1 : Nat) = 135 from rfl, ← hx, lane_xorBytesFrom _ _ _ (by simp; omega) j hj, lane_xorWords _ _ _ hj]
  congr 1
  by_cases hj17 : j < 17
  · simp [hj17]
  · simp only [hj17, ↓reduceIte]
    exact placed_high _ _ _ (by simp; omega)

/-- **A refill's copy.** The sponge the model permutes at a refill, `pre` absorbed in its block and
the padding `0x1C` at the next byte and `0x80` at byte 135, is the permutation of the sponge before
the block with the words of `pre` and the padding xored into the rate: what a refill lane of the
transcript program permutes (`st ^ V`). -/
theorem refill_copy (pre : List UInt8) (st : KeccakState) (h : pre.length < keccakRate) :
    keccakP12 (xorByteKs (xorByteKs (absorbByteList pre st 0).1 pre.length 0x1C) (keccakRate - 1) 0x80) =
      keccakP12 (xorWords st (fun j => placed pre 0 j ^^^ placed [0x1C] pre.length j ^^^ placed [0x80] 135 j)) := by
  rw [absorb_noperm _ _ _ (by simpa using h)]
  apply congrArg keccakP12
  apply ks_ext
  intro j hj
  simp only [keccakRate] at h
  have e1 : xorByteKs (xorByteKs (xorBytesFrom pre st 0) pre.length 0x1C) 135 0x80 =
      xorBytesFrom [0x80] (xorBytesFrom [0x1C] (xorBytesFrom pre st 0) pre.length) 135 := by
    simp [xorBytesFrom]
  simp only [keccakRate, show (136 - 1 : Nat) = 135 from rfl]
  rw [e1, lane_xorBytesFrom _ _ _ (by simp) j hj, lane_xorBytesFrom _ _ _ (by simp; omega) j hj,
    lane_xorBytesFrom _ _ _ (by omega) j hj, lane_xorWords _ _ _ hj]
  by_cases hj17 : j < 17
  · simp only [hj17, ↓reduceIte, UInt64.xor_assoc]
  · simp only [hj17, ↓reduceIte]
    rw [placed_high pre 0 j (by omega), placed_high [0x1C] _ j (by simp; omega), placed_high [0x80] _ j (by simp; omega)]
    simp


end PanZk.Zkvm.SemVmTranscript

#assert_std_axioms PanZk.Zkvm.SemVmTranscript.absorb_block
#assert_std_axioms PanZk.Zkvm.SemVmTranscript.refill_copy
