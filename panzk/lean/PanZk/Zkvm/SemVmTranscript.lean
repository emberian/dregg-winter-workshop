import PanZk.Zkvm.SemVmRegionsEmit
import Dsig.Spine.BinPcsVerify

/-! # `PanZk.Zkvm.SemVmTranscript` — the `BinPcs` verifier's word-duplex transcript as a `sem_vm` program

`Dsig.Spine.BinPcsVerify.coins` replays the word duplex (`Dsig.Emit.Duplex`, `wire.md` §2.1):
each call `call(st, sigma)` takes `0 ≤ k ≤ 16` 64-bit message words, xors them into state words
`0 .. k - 1`, xors the pad byte `0x30` (`DOMAIN_DUPLEX`) into word `k` and `0x80` into the top
byte of word `16`, permutes `Keccak-p[1600, 12]`, and exposes the `17` rate words. No labels, no
byte framing, and no odd-byte shifts.

For a plan-table row, a start mode (`.fresh proto enc` for a bare opening, or `.bound enc` for an
opening inside a proof resuming from an aligned 25-word `DuplexState` under `Binding::InProof`),
and a claim count, the exact sequence of duplex calls `CallLane` is a compile-time constant:

* `A` (arena words `0 .. aWords - 1`): all absorbed words in chronological order, word-aligned.
* `O` (arena words `oBase .. oBase + 18 * nSqueeze - 1`): `17` output words (padded to `18` = 9
  cells) for every squeezing call whose output is drawn as challenges.
* `q` (arena words `qW .. qW + nq - 1`): the `nq` sampled query indices reduced to `bits` bits.
* For `OpeningEncoding.merged`: `pCell`, `sCell`, `kCell` hold the advice for `qSrc` (region `2`),
  which checks that `s_0 < .. < s_(K-1)` is the sorted, deduplicated set of sampled queries.
* For `OpeningEncoding.canopyPaths`: no sorting or deduplication (`qSrc` is omitted); each sampled
  query is verified independently in drawn order.

Region `1` (`txSrc`) is a chain of `L` lanes carrying the 25-word sponge state (`SP.callNext`).
Lane `u` reads its 91-word template from a public table (`SP.tread`, keyed by `u`), verifies any
constant words in `A`, forms the padded input block `st ^ (c & dm) ^ pad`, runs `SP.perm`, checks
`O[k]` on squeezing calls, checks `out[0] & powMask = 0` on the grinding call, and checks each
query word `out[w] & bitsMask = q_i`. -/

namespace PanZk.Zkvm.SemVmTranscript

open PanZk.Zkvm.SemVmRegionsEmit
open Dsig.Spine.BinPcsVerify (lbl le64 leNat chunks Transcript)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false

/-! ## 1. Encoding, start mode, and the word-duplex schedule -/

/-- How the opening encodes its Merkle proofs (`wire.md` §3.3, `dsig_binfield::OpeningEncoding`). -/
inductive OpeningEncoding where
  | merged
  | canopyPaths
  deriving DecidableEq, Repr, Inhabited

def OpeningEncoding.tag : OpeningEncoding → Nat
  | .merged => 0
  | .canopyPaths => 1

/-- `BinPcsParams::descriptor_words` at row `r` with encoding `enc`, TurboSHAKE256 Merkle trees at the
target's digest width (the encoding word carries `4 · widthCode`), and canonical coset offset `2^d0`. -/
def descriptorWordsEnc (r : Row) (enc : OpeningEncoding) : List Nat :=
  [Dsig.Spine.BinPcsVerify.descriptorVersion, r.bitVars, r.logInvRate, r.queries,
    Dsig.Spine.BinPcsVerify.tag r.target, r.powBits, r.finalVars,
    enc.tag + 4 * Dsig.Spine.BinPcsVerify.widthCode r.target.digestBytes, 2 ^ r.shape.d0, r.folds.length] ++ r.folds

/-- Where the opening's transcript starts:
* `.fresh proto enc`: bare opening starting from `BinTranscript::new(proto)` and absorbing
  `bindStatement` (descriptor, claim count, points, values, root).
* `.bound enc`: inside-a-proof opening (`Binding::InProof`) resuming from an aligned 25-word
  `DuplexState` (with nothing pending) and absorbing none of the statement. -/
inductive TxStart where
  | fresh (proto : List UInt8) (enc : OpeningEncoding := .merged)
  | bound (enc : OpeningEncoding := .merged)
  deriving DecidableEq, Repr

def TxStart.encoding : TxStart → OpeningEncoding
  | .fresh _ enc => enc
  | .bound enc => enc

def TxStart.isBound : TxStart → Bool
  | .fresh _ _ => false
  | .bound _ => true

/-- A word of the absorbed stream `A`: a compile-time constant word or a prover-supplied word. -/
inductive SW where
  | c (v : BitVec 64)
  | d
  deriving DecidableEq, Repr, Inhabited

/-- An event of the word-duplex transcript: absorbing words or drawing `n` challenge words. -/
inductive Ev where
  | abs (ws : List SW)
  | draw (name : String) (n : Nat)
  deriving Repr

/-- Word offsets inside `A` of every proof and statement field absorbed by the transcript.
For `.bound`, `rootPos = none` and `points = values = []` (they live in dedicated statement cells
of the arena instead of the transcript stream). -/
structure StreamOffsets where
  rootPos : Option Nat
  points : List Nat
  values : List Nat
  lanes : List Nat
  sumcheck : List Nat
  terms : List Nat
  innerRoots : List Nat
  finalPos : Nat
  noncePos : Nat
  deriving Repr, Inhabited

/-- `Duplex::absorb_bytes`: length word followed by little-endian zero-padded 8-byte chunks. -/
def bytesWords (bs : List UInt8) : List (BitVec 64) :=
  BitVec.ofNat 64 bs.length :: (chunks 8 bs).map fun c => BitVec.ofNat 64 (leNat c)

/-- A challenge: the squeezing call index `squeeze` (`0 .. nSqueeze - 1`), first rate word `word`,
and width `n` words. -/
structure Chal where
  name : String
  squeeze : Nat
  word : Nat
  n : Nat
  deriving Repr

/-- The words of a Merkle digest at row `r`'s target: its TurboSHAKE256 trees' digest width
(`Target.digestBytes`, `48` or `32` bytes) in 64-bit words. -/
def digestWords (r : Row) : Nat := r.target.digestBytes / 8

theorem digestWords_bytes (r : Row) : 8 * digestWords r = r.target.digestBytes := by
  unfold digestWords Dsig.ConcreteSecurity.BinPcsPlan.Target.digestBytes; cases r.target <;> rfl

theorem digestWords_le (r : Row) : 4 ≤ digestWords r ∧ digestWords r ≤ 6 := by
  unfold digestWords Dsig.ConcreteSecurity.BinPcsPlan.Target.digestBytes; cases r.target <;> decide

/-- The word-duplex events of `BinPcsVerify.coins` (bare or bound) for row `r`, start `start` and
`nClaims` claims, together with the exact word offsets of every absorbed item in `A`. -/
def txEvents (r : Row) (start : TxStart) (nClaims : Nat) : List Ev × StreamOffsets := Id.run do
  let mut evs : Array Ev := #[]
  let mut cur : Nat := 0
  let mut rootPos : Option Nat := none
  let mut points : Array Nat := #[]
  let mut values : Array Nat := #[]
  let mut lanes : Array Nat := #[]
  let mut sumcheck : Array Nat := #[]
  let mut terms : Array Nat := #[]
  let mut innerRoots : Array Nat := #[]
  match start with
  | .fresh proto enc =>
    let hdr : List (BitVec 64) :=
      [BitVec.ofNat 64 Transcript.formatWord] ++ bytesWords proto ++
      (descriptorWordsEnc r enc).map (BitVec.ofNat 64) ++ [BitVec.ofNat 64 nClaims]
    evs := evs.push (.abs (hdr.map .c))
    cur := cur + hdr.length
    for _ in List.range nClaims do
      points := points.push cur
      evs := evs.push (.abs (List.replicate (5 * r.bitVars) .d))
      cur := cur + 5 * r.bitVars
      values := values.push cur
      evs := evs.push (.abs (List.replicate 5 .d))
      cur := cur + 5
    rootPos := some cur
    evs := evs.push (.abs (List.replicate (digestWords r) .d))
    cur := cur + digestWords r
  | .bound _ => pure ()
  for _ in List.range nClaims do
    lanes := lanes.push cur
    evs := evs.push (.abs (List.replicate (64 * 5) .d))
    cur := cur + 64 * 5
  evs := evs.push (.draw "eta" 5)
  evs := evs.push (.draw "alpha" 5)
  let nStages := r.folds.length
  for s in List.range nStages do
    let k := r.folds.getD s 0
    for _ in List.range k do
      sumcheck := sumcheck.push cur
      evs := evs.push (.abs (List.replicate 10 .d))
      cur := cur + 10
      terms := terms.push cur
      evs := evs.push (.abs (List.replicate 10 .d))
      cur := cur + 10
      evs := evs.push (.draw "alpha_j" 5)
      evs := evs.push (.draw "beta_j" 5)
    if s + 1 < nStages then
      innerRoots := innerRoots.push cur
      evs := evs.push (.abs (List.replicate (digestWords r) .d))
      cur := cur + digestWords r
  let finalPos := cur
  let finWords := 5 * (2 ^ r.finalVars + 1)
  evs := evs.push (.abs (List.replicate finWords .d))
  cur := cur + finWords
  for _ in List.range r.finalVars do
    sumcheck := sumcheck.push cur
    evs := evs.push (.abs (List.replicate 10 .d))
    cur := cur + 10
    evs := evs.push (.draw "r_j" 5)
  let noncePos := cur
  evs := evs.push (.abs [.d])
  cur := cur + 1
  evs := evs.push (.draw "pow" 1)
  for _ in List.range r.queries do
    evs := evs.push (.draw "query" 1)
  return (evs.toList,
    ⟨rootPos, points.toList, values.toList, lanes.toList, sumcheck.toList, terms.toList,
      innerRoots.toList, finalPos, noncePos⟩)

/-! ## 2. Compiling the duplex schedule into call lanes and templates -/

/-- One `Keccak-p[1600, 12]` duplex call: absorbs `inLen ≤ 16` words starting at `A[inOff]`,
and when `squeezeIdx = some k`, writes/checks its `17` rate output words at `O[k]`. -/
structure CallLane where
  inOff : Nat
  inLen : Nat
  squeezeIdx : Option Nat
  deriving DecidableEq, Repr

/-- Simulate `Dsig.Emit.Duplex` over `evs`: returns the flat absorbed word array `A`, the list of
duplex calls in execution order, the number of squeezing calls, and the challenge locations. -/
def compileDuplex (evs : List Ev) : Array SW × List CallLane × Nat × List Chal := Id.run do
  let mut stream : Array SW := #[]
  let mut lanes : Array CallLane := #[]
  let mut chals : Array Chal := #[]
  let mut pendingStart : Nat := 0
  let mut pendingLen : Nat := 0
  let mut squeezing : Bool := false
  let mut pos : Nat := 0
  let mut curSq : Nat := 0
  let mut nextSq : Nat := 0
  for ev in evs do
    match ev with
    | .abs ws =>
      for w in ws do
        if squeezing then
          squeezing := false
          pendingStart := stream.size
          pendingLen := 0
          pos := 0
        if pendingLen == 16 then
          lanes := lanes.push ⟨pendingStart, 16, none⟩
          pendingStart := stream.size
          pendingLen := 0
        stream := stream.push w
        pendingLen := pendingLen + 1
    | .draw name n =>
      if !squeezing then
        lanes := lanes.push ⟨pendingStart, pendingLen, some nextSq⟩
        curSq := nextSq
        nextSq := nextSq + 1
        squeezing := true
        pendingLen := 0
        pos := 0
      else if pos + n > 17 then
        lanes := lanes.push ⟨stream.size, 0, some nextSq⟩
        curSq := nextSq
        nextSq := nextSq + 1
        pos := 0
      chals := chals.push ⟨name, curSq, pos, n⟩
      pos := pos + n
  return (stream, lanes.toList, nextSq, chals.toList)

def onesW : BitVec 64 := BitVec.allOnes 64

/-- Word `i` of `A` (a constant `0` past its end). -/
def swAt (a : Array SW) (i : Nat) : SW := if h : i < a.size then a[i] else .c 0#64

/-- The transcript's arena layout:
* `0 .. aWords - 1`: absorbed words `A` (followed by ≥ 18 zero padding words, even).
* `oBase .. oBase + 18 * nSqueeze - 1`: `17` output words per squeezing call (`18` words = 9 cells
  each, even).
* `qW .. qW + nq - 1`: sampled query words `q_i` (with 18 zero words before and after).
* For `.merged`: `pCell` (`nq` pair cells), `sCell` (`nq + 1` pair cells), `kCell` (`1` cell),
  `endCell = kCell + 1`.
* For `.canopyPaths`: `pCell = sCell = kCell = 0`, `endCell = (qW + nq + 18 + 1) / 2`. -/
structure TxArena where
  aWords : Nat
  oBase : Nat
  nSqueeze : Nat
  qW : Nat
  pCell : Nat
  sCell : Nat
  kCell : Nat
  endCell : Nat
  deriving Repr

def txArena (streamLen nSqueeze nq : Nat) (enc : OpeningEncoding) : TxArena :=
  let aWords := (streamLen + 18 + 1) / 2 * 2
  let oBase := aWords
  let qW := oBase + 18 * nSqueeze + 18
  match enc with
  | .merged =>
    let pCell := (qW + nq + 18 + 1) / 2
    let sCell := pCell + nq
    let kCell := sCell + nq + 1
    ⟨aWords, oBase, nSqueeze, qW, pCell, sCell, kCell, kCell + 1⟩
  | .canopyPaths =>
    let endCell := (qW + nq + 18 + 1) / 2
    ⟨aWords, oBase, nSqueeze, qW, 0, 0, 0, endCell⟩

/-- The challenges in squeezing call `k`: the grinding word's position (always `some 0` on the
grinding call) and each query's `(wordPos, queryIdx)`. -/
def blockWords (chals : List Chal) (k : Nat) : Option Nat × List (Nat × Nat) :=
  let qs := (chals.filter (·.name == "query")).zipIdx
  ((chals.find? fun c => c.name == "pow" && c.squeeze == k).map (·.word),
    (qs.filter fun (c, _) => c.squeeze == k).map fun (c, i) => (c.word, i))

/-- Width of a lane's public template row (`txSrc`). -/
def templateWidth : Nat := 91

/-- The 91 template words of a duplex call lane:
* `0..9`: `inCell, inPar, hasIn, isSqueeze, outCell, isPow, hasQ, qcell, qpar, pad16`
* `10..25`: `dm[16]` (all ones for active absorbed words `w < inLen`, zero otherwise)
* `26..41`: `pad[16]` (`0x30` at `w = inLen` when `inLen < 16`, zero otherwise)
* `42..57`: `cm[16]` (all ones for compile-time constant words, zero otherwise)
* `58..73`: `cv[16]` (expected value of compile-time constant words, zero otherwise)
* `74..90`: `sel[17]` (all ones at query output words of this call, zero otherwise). -/
def template (a : Array SW) (ar : TxArena) (chals : List Chal) (l : CallLane) : List (BitVec 64) :=
  let hasIn : BitVec 64 := if l.inLen > 0 then onesW else 0#64
  let inCell : BitVec 64 := if l.inLen > 0 then BitVec.ofNat 64 (l.inOff / 2) else 0#64
  let inPar : BitVec 64 := if l.inLen > 0 && l.inOff % 2 == 1 then onesW else 0#64
  let (isSq, outCell, isPow, hasQ, qcell, qpar, sel) := match l.squeezeIdx with
    | none => (0#64, 0#64, 0#64, 0#64, 0#64, 0#64, List.replicate 17 0#64)
    | some k =>
      let (pw, qs) := blockWords chals k
      let isQ (w : Nat) : Bool := qs.any (·.1 == w)
      let sel := (List.range 17).map fun w => if isQ w then onesW else 0#64
      let aw0 := match qs.head? with
        | some (w0, i0) => ar.qW + i0 - w0
        | none => ar.qW
      (onesW, BitVec.ofNat 64 ((ar.oBase + 18 * k) / 2),
        if pw == some 0 then onesW else 0#64,
        if !qs.isEmpty then onesW else 0#64,
        BitVec.ofNat 64 (aw0 / 2),
        if aw0 % 2 == 1 then onesW else 0#64,
        sel)
  let pad16 : BitVec 64 :=
    if l.inLen == 16 then 0x8000000000000030#64 else 0x8000000000000000#64
  let dm := (List.range 16).map fun w => if w < l.inLen then onesW else 0#64
  let pad := (List.range 16).map fun w => if w == l.inLen then 0x30#64 else 0#64
  let cm := (List.range 16).map fun w =>
    if w < l.inLen then match swAt a (l.inOff + w) with | .c _ => onesW | .d => 0#64 else 0#64
  let cv := (List.range 16).map fun w =>
    if w < l.inLen then match swAt a (l.inOff + w) with | .c v => v | .d => 0#64 else 0#64
  [inCell, inPar, hasIn, isSq, outCell, isPow, hasQ, qcell, qpar, pad16] ++
    dm ++ pad ++ cm ++ cv ++ sel

/-- Everything the transcript program and its advice need for one row and start mode. -/
structure TxPlan where
  stream : Array SW
  offsets : StreamOffsets
  lanes : List CallLane
  nSqueeze : Nat
  chals : List Chal
  /-- Per lane, its 91-word template row of the public table. -/
  table : List (List (BitVec 64))
  arena : TxArena
  /-- Query words reduced to `bits` bits (`d0 - f0`). -/
  bits : Nat
  powBits : Nat
  nq : Nat
  encoding : OpeningEncoding
  isBound : Bool

def txPlan (r : Row) (start : TxStart) (nClaims : Nat) : TxPlan :=
  let (evs, offs) := txEvents r start nClaims
  let (sa, lanes, nSq, chals) := compileDuplex evs
  let bits := r.shape.d0 - r.folds.headD 0
  let nq := r.queries
  let ar := txArena sa.size nSq nq start.encoding
  let tbl := lanes.map (template sa ar chals)
  ⟨sa, offs, lanes, nSq, chals, tbl, ar, bits, r.powBits, nq, start.encoding, start.isBound⟩

/-! ## 3. The program -/

/-- Which of the lane's checks the program makes (all enabled by default; tests disable one at a
time to show that each refusal comes from its own check). -/
structure TxChecks where
  consts : Bool := true
  block : Bool := true
  chal : Bool := true
  deriving DecidableEq, Repr

/-- The duplex chain's lane (region `o + 1`, `o` the base of the opening's region ids): `L`
lanes carrying the 25-word Keccak state.
Lane `u` reads its 91-word template from public table `tbl` (keyed by `u`), reads up to 16
absorbed words from `A`, checks constants, xors message + `0x30` + `0x80 << 56` into `st`,
permutes via `SP.perm`, checks `O[k]` on squeezing calls, checks grinding (`out[0] & powMask = 0`)
and sampled query words (`out[w] & bitsMask = q_i`), and hands `o` to lane `u + 1`. -/
def txSrc (L bits powBits : Nat) (tbl : List (List (BitVec 64))) (ck : TxChecks := {}) (o : Nat := 0) :
    SemSrc := SP.regionC (o + 1) "binpcs_transcript" 1 25 do
  let one ← SP.const 1#64
  let selfId ← SP.const (BitVec.ofNat 64 (o + 1))
  let u ← SP.arg0
  let n ← SP.arg1
  let st ← (List.range 25).mapM SP.carryIn
  let z ← SP.const 0#64
  let bitsMask ← SP.const (BitVec.ofNat 64 (if bits = 0 then 0 else 2 ^ bits - 1))
  let powMask ← SP.const (BitVec.ofNat 64 (if powBits = 0 then 0 else 2 ^ powBits - 1))
  -- 91-word template for call `u`
  let tw ← SP.tread one u tbl (.shift 0) templateWidth
  let inCell := tw.getD 0 z
  let inPar := tw.getD 1 z
  let hasIn := tw.getD 2 z
  let isSq := tw.getD 3 z
  let outCell := tw.getD 4 z
  let isPow := tw.getD 5 z
  let hasQ := tw.getD 6 z
  let qcell := tw.getD 7 z
  let qpar := tw.getD 8 z
  let pad16 := tw.getD 9 z
  let dm := (tw.drop 10).take 16
  let pad := (tw.drop 26).take 16
  let cm := (tw.drop 42).take 16
  let cv := (tw.drop 58).take 16
  let sel := (tw.drop 74).take 17
  -- Read up to 16 message words from `A` at word `2 * inCell + inPar`
  let ccells ← (List.range 9).mapM fun i => do
    let ad ← if i = 0 then pure inCell else SP.addK inCell (BitVec.ofNat 64 i)
    SP.consRead hasIn ad
  let cw := ccells.flatMap fun (x, y) => [x, y]
  let c ← (List.range 16).mapM fun w => SP.mux inPar (cw.getD (w + 1) z) (cw.getD w z)
  -- Verify compile-time constant words in `A`
  let v ← (List.range 16).mapM fun w => do
    let x ← SP.and (c.getD w z) (cm.getD w z)
    SP.xor x (cv.getD w z)
  let vacc ← v.foldlM (fun a d => SP.or a d) z
  let badV ← SP.neZero vacc
  -- Form padded duplex input: `st[w] ^ (c[w] & dm[w]) ^ pad[w]` for `w < 16`, `st[16] ^ pad16`
  let inp ← (List.range 25).mapM fun w =>
    if w < 16 then do
      let mw ← SP.and (c.getD w z) (dm.getD w z)
      let xp ← SP.xor mw (pad.getD w z)
      SP.xor (st.getD w z) xp
    else if w = 16 then
      SP.xor (st.getD 16 z) pad16
    else
      pure (st.getD w z)
  let o ← SP.perm inp
  -- On a squeezing call, verify `O[k]` (17 rate words at cell `outCell .. outCell + 8`)
  let bcells ← (List.range 9).mapM fun i => do
    let ad ← if i = 0 then pure outCell else SP.addK outCell (BitVec.ofNat 64 i)
    SP.consRead isSq ad
  let bw := bcells.flatMap fun (x, y) => [x, y]
  let bdiffs ← (List.range 17).mapM fun w => SP.xor (bw.getD w z) (o.getD w z)
  let bacc ← bdiffs.foldlM (fun a d => SP.or a d) z
  let bnz ← SP.neZero bacc
  let badB ← SP.and bnz isSq
  -- Verify grinding (`out[0] & powMask = 0`) and sampled query words (`out[w] & bitsMask = q_i`)
  let qcells ← (List.range 9).mapM fun i => do
    let ad ← if i = 0 then pure qcell else SP.addK qcell (BitVec.ofNat 64 i)
    SP.consRead hasQ ad
  let qw := qcells.flatMap fun (x, y) => [x, y]
  let cdiffs ← (List.range 17).mapM fun w => do
    let q ← SP.mux qpar (qw.getD (w + 1) z) (qw.getD w z)
    let ow := o.getD w z
    let x ← SP.and ow bitsMask
    let y ← SP.xor x q
    SP.and y (sel.getD w z)
  let pdiff ← SP.and (o.getD 0 z) powMask
  let pbad ← SP.and pdiff isPow
  let cacc ← (pbad :: cdiffs).foldlM (fun a d => SP.or a d) z
  let cnz ← SP.neZero cacc
  let badC ← SP.and cnz isSq
  let bad1 ← SP.or (if ck.chal then badC else z) (if ck.consts then badV else z)
  let bad ← SP.or bad1 (if ck.block then badB else z)
  SP.trapIf bad
  -- Advance to the next call lane carrying the updated 25-word state `o`
  let u1 ← SP.addK u 1#64
  let lc ← SP.const (BitVec.ofNat 64 L)
  let more ← SP.ltu u1 lc
  let r ← SP.callNext more selfId u1 n o
  SP.mux more r u

/-- Word `i` of the arena from word `base` on: its cell and parity. -/
def readWord (en base i : Nat) : SP Nat := do
  let a ← SP.addK i (BitVec.ofNat 64 base)
  let c ← SP.shr a 1
  let (x, y) ← SP.consRead en c
  -- `mux` selects on bit 0 of the address: the cell's second word at an odd address
  SP.mux a y x

/-- The query list's lane (region `o + 2`, `OpeningEncoding.merged` only), lane `i` of `Q`, `K = arg1`:
`q_i` is `s_(p_i)` with `p_i < K`; for `i < K`, `s_i < s_(i+1)` (when `i + 1 < K`) and `s_i = q_(r_i)`
with `r_i < Q`. With `K ≤ Q` (the entry's check), every `s_j` is checked, so `s_0 < .. < s_(K-1)`
is exactly the sorted, deduplicated set of sampled queries. -/
def qSrc (ar : TxArena) (nq : Nat) (o : Nat := 0) : SemSrc := SP.region (o + 2) "binpcs_queries" 1 do
  let one ← SP.const 1#64
  let selfId ← SP.const (BitVec.ofNat 64 (o + 2))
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

/-- The entry's head: the constants `1`, the chain's id, `0` and `L`, the start state (the zero
sponge for `.fresh`, the 25 words at cells `sp ..` for `.bound`) and the call of the duplex chain
(region `o + 1`) on lane `0`; it returns the constants `1` and `0`, the state's words and the
chain's return value. -/
def txEntryHead (L : Nat) (sp : Option Nat) (o : Nat) : SP (Nat × Nat × List Nat × Nat) := do
  let one ← SP.const 1#64
  let txId ← SP.const (BitVec.ofNat 64 (o + 1))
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
  let r ← SP.callC one txId z lc (if st.isEmpty then List.replicate 25 z else st)
  return (one, z, st, r)

/-- The entry's tail: for `.merged` the query list (region `o + 2`) on the deduplicated query
count `K ≤ Q`, then `more st k r`. -/
def txEntryTail (ar : TxArena) (nq : Nat) (enc : OpeningEncoding) (more : List Nat → Nat → Nat → SP Nat) (o : Nat)
    (one z : Nat) (st : List Nat) (r : Nat) : SP Nat :=
  match enc with
  | .merged =>
    if nq = 0 then
      more st z r
    else do
      let qId ← SP.const (BitVec.ofNat 64 (o + 2))
      let kc ← SP.const (BitVec.ofNat 64 ar.kCell)
      let (k, _) ← SP.consRead one kc
      let qc ← SP.const (BitVec.ofNat 64 nq)
      let kq ← SP.ltu qc k
      SP.trapIf kq
      let _ ← SP.callC one qId z k []
      more st k r
  | .canopyPaths => do
    let qc ← SP.const (BitVec.ofNat 64 nq)
    more st qc r

/-- The entry (region `o`): runs the duplex chain (region `o + 1`) from either the zero sponge
(`.fresh`) or the 25-word aligned `DuplexState` at cells `sp ..` (`.bound`), then for `.merged`
runs `qSrc` (region `o + 2`) on the deduplicated query count `K ≤ Q`, then calls `more st k r`
(`SemVmQueryPhase` or `pure r`). A book that holds the opening's regions after regions of its own
builds them at the base `o` where they start; a standalone book has `o = 0`. -/
def txEntrySrc (L : Nat) (ar : TxArena) (nq : Nat) (enc : OpeningEncoding) (sp : Option Nat := none)
    (more : List Nat → Nat → Nat → SP Nat := fun _ _ r => pure r) (o : Nat := 0) : SemSrc :=
    SP.region o "binpcs_transcript_entry" 1 do
  let (one, z, st, r) ← txEntryHead L sp o
  txEntryTail ar nq enc more o one z st r

/-- The transcript alone, for a fresh plan. -/
def txBook (name : String) (p : TxPlan) (ck : TxChecks := {}) : SemBook :=
  { name, hashKind := .turboShake12, rootMode := .retWord,
    srcs := [txEntrySrc p.lanes.length p.arena p.nq p.encoding,
        txSrc p.lanes.length p.bits p.powBits p.table ck] ++
      (if p.encoding == .merged && p.nq > 0 then [qSrc p.arena p.nq] else []) }

/-! ## 4. Artifacts -/

def pushU64 (ba : ByteArray) (x : BitVec 64) : ByteArray :=
  (List.range 8).foldl (fun ba i => ba.push ((x.toNat >>> (8 * i)) % 256).toUInt8) ba

/-- Encode `TxPlan` for the Rust prover/test harness:
* header (14 words): `aWords, oBase, nSqueeze, qW, pCell, sCell, kCell, endCell, bits, nq,
  encTag, isBound, lanes, templateWidth`
* `table`: `lanes * templateWidth` words
* `chals`: count followed by `(squeeze, word, n)` triples
* `squeezeLanes`: count (`nSqueeze`) followed by lane index of each squeezing call. -/
def encodeTxPlan (p : TxPlan) : ByteArray :=
  let ba := [p.arena.aWords, p.arena.oBase, p.arena.nSqueeze, p.arena.qW,
    p.arena.pCell, p.arena.sCell, p.arena.kCell, p.arena.endCell,
    p.bits, p.nq, p.encoding.tag, if p.isBound then 1 else 0,
    p.lanes.length, templateWidth].foldl (fun ba x => pushU64 ba (BitVec.ofNat 64 x)) ByteArray.empty
  let ba := p.table.foldl (fun ba b => b.foldl pushU64 ba) ba
  let ba := pushU64 ba (BitVec.ofNat 64 p.chals.length)
  let ba := p.chals.foldl (fun ba c =>
    pushU64 (pushU64 (pushU64 ba (BitVec.ofNat 64 c.squeeze)) (BitVec.ofNat 64 c.word)) (BitVec.ofNat 64 c.n)) ba
  let sl := (p.lanes.zipIdx).filterMap fun (l, i) =>
    if l.squeezeIdx.isSome then some i else none
  let ba := pushU64 ba (BitVec.ofNat 64 sl.length)
  sl.foldl (fun ba i => pushU64 ba (BitVec.ofNat 64 i)) ba

/-- The plan-table row of `bitVars` bits at `target`. -/
def shippedRow (bitVars : Nat) (t : Dsig.ConcreteSecurity.BinPcsPlan.Target) : Option Row :=
  Dsig.ConcreteSecurity.BinPcsPlan.shippedRows.find? fun r => r.bitVars == bitVars && r.target == t

/-- The known-answer shapes (matching `Dsig.Spine.BinPcsVerifyKatData`): name, row, claims. -/
def txShapes : List (String × Nat × Dsig.ConcreteSecurity.BinPcsPlan.Target × Nat) :=
  [("c13", 13, .classical128, 1), ("c17", 17, .classical128, 3), ("c22", 22, .classical128, 2),
    ("c16", 16, .classical128, 1), ("offcode0", 16, .classical128, 1), ("offcode25", 16, .classical128, 1),
    ("q13", 13, .qrom128, 2), ("q17", 17, .qrom128, 1), ("q18", 18, .qrom128, 1)]

def emitTxArtifacts (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  for (name, bits, t, nc) in txShapes do
    match shippedRow bits t with
    | none => throw (IO.userError s!"no row {name}")
    | some r =>
      let p := txPlan r (.fresh (lbl s!"binpcs-kat/{name}") .merged) nc
      let book := txBook s!"tx_{name}" p
      IO.FS.writeBinFile s!"{outDir}/tx_{name}.sembook" (encodeSemBook book)
      IO.FS.writeBinFile s!"{outDir}/tx_{name}.txplan" (encodeTxPlan p)
      if name == "c17" then
        IO.FS.writeBinFile s!"{outDir}/tx_{name}_noc.sembook" (encodeSemBook (txBook s!"tx_{name}_noc" p { chal := false }))
      if name == "c13" then
        for (tag, ck) in [("nov", ({ consts := false } : TxChecks)), ("nob", { block := false }),
            ("noc", { chal := false })] do
          IO.FS.writeBinFile s!"{outDir}/tx_{name}_{tag}.sembook" (encodeSemBook (txBook s!"tx_{name}_{tag}" p ck))
      IO.println s!"TX {name}: words {p.stream.size}, squeezes {p.nSqueeze}, lanes {p.lanes.length}, challenges {p.chals.length}, queries {p.nq}"
      for rg in book.regions do
        IO.println s!"  region {rg.src.name}: words={rg.circuit.numWords}, andRows={rg.circuit.andRows.length}, mulRows={rg.circuit.mulRows.length}, effects={rg.effects.length}"

/-! ## 5. The word duplex, lane by lane

`Dsig.Emit.Duplex.call` absorbs `sigma`'s bytes one byte at a time via `absorbByteList`, then
xors `0x30` at byte `8 * |sigma|` and `0x80` at byte `135`, and permutes. Each lane of `txSrc`
xors the `17` rate words `callWord sigma` into `st` and calls `SP.perm`.

`call_eq_xorWords` proves that these compute the exact same `KeccakState` for every `sigma` of
length `≤ 16`, and `call_output_eq_turboShake256_xorWords` lifts `Dsig.Emit.Duplex.call_output_eq_turboShake256`
directly to the lane's word-XOR formulation. -/

open Dsig.Emit (KeccakState keccakP12 xorLaneKs getLaneKs xorByteKs absorbByteList keccakRate)
open Dsig.Emit.Duplex (wordBytes wordsBytes padBlock blocks chain output)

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
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  all_goals obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 := by omega
  all_goals simp [xorLaneKs, getLaneKs]

/-- Lane `j` of bytes `bs` placed from byte `p` on. -/
def placed : List UInt8 → Nat → Nat → UInt64
  | [], _, _ => 0
  | b :: bs, p, j => (if p / 8 = j then b.toUInt64 <<< ((p % 8) * 8).toUInt64 else 0) ^^^ placed bs (p + 1) j

/-- The sponge with bytes `bs` xored in from byte `p` on, one at a time. -/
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

theorem placed_append (xs ys : List UInt8) : ∀ (p j : Nat),
    placed (xs ++ ys) p j = placed xs p j ^^^ placed ys (p + xs.length) j := by
  induction xs with
  | nil => intro p j; simp [placed]
  | cons b xs ih =>
    intro p j
    simp only [List.cons_append, placed, ih, List.length_cons, UInt64.xor_assoc]
    rw [show p + 1 + xs.length = p + (xs.length + 1) by omega]

theorem byte_slice_testBit (w s : UInt64) (i : Nat) (hs : s.toNat < 64) :
    (((w >>> s).toUInt8.toUInt64 <<< s).toNat).testBit i =
      (decide (s.toNat ≤ i ∧ i < s.toNat + 8 ∧ i < 64) && w.toNat.testBit i) := by
  have hs1 : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8,
    hs1, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < 64
  · by_cases hge : s.toNat ≤ i
    · by_cases hlt : i - s.toNat < 8
      · have h1 : s.toNat ≤ i ∧ i < s.toNat + 8 ∧ i < 64 := by omega
        have h2 : s.toNat + (i - s.toNat) = i := by omega
        simp [hi, hge, hlt, h1, h2]
      · have hlt2 : ¬ i < s.toNat + 8 := by omega
        simp [hi, hge, hlt, hlt2]
    · simp [hi, hge]
  · simp [hi]

theorem placed_wordBytes_reassemble (w : UInt64) :
    ((w.toUInt8.toUInt64 <<< 0) ^^^
     ((w >>> 8).toUInt8.toUInt64 <<< 8) ^^^
     ((w >>> 16).toUInt8.toUInt64 <<< 16) ^^^
     ((w >>> 24).toUInt8.toUInt64 <<< 24) ^^^
     ((w >>> 32).toUInt8.toUInt64 <<< 32) ^^^
     ((w >>> 40).toUInt8.toUInt64 <<< 40) ^^^
     ((w >>> 48).toUInt8.toUInt64 <<< 48) ^^^
     ((w >>> 56).toUInt8.toUInt64 <<< 56)) = w := by
  have hw0 : w.toUInt8.toUInt64 <<< 0 = (w >>> 0).toUInt8.toUInt64 <<< 0 := by simp
  rw [hw0]
  have hExt : ∀ a b : UInt64, a.toNat = b.toNat → a = b :=
    fun _ _ h => UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  apply hExt
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_xor, Nat.testBit_xor,
    byte_slice_testBit w 0 i (by decide),
    byte_slice_testBit w 8 i (by decide),
    byte_slice_testBit w 16 i (by decide),
    byte_slice_testBit w 24 i (by decide),
    byte_slice_testBit w 32 i (by decide),
    byte_slice_testBit w 40 i (by decide),
    byte_slice_testBit w 48 i (by decide),
    byte_slice_testBit w 56 i (by decide),
    show (0 : UInt64).toNat = 0 from rfl,
    show (8 : UInt64).toNat = 8 from rfl,
    show (16 : UInt64).toNat = 16 from rfl,
    show (24 : UInt64).toNat = 24 from rfl,
    show (32 : UInt64).toNat = 32 from rfl,
    show (40 : UInt64).toNat = 40 from rfl,
    show (48 : UInt64).toNat = 48 from rfl,
    show (56 : UInt64).toNat = 56 from rfl]
  by_cases hi : i < 64
  · have h1 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
              (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
    rcases h1 with h | h | h | h | h | h | h | h
    · simp [show i < 8 by omega, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega,
        show ¬ 32 ≤ i by omega, show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega, hi]
    · simp [show ¬ i < 8 by omega, show 8 ≤ i by omega, show i < 16 by omega, show ¬ 16 ≤ i by omega,
        show ¬ 24 ≤ i by omega, show ¬ 32 ≤ i by omega, show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega,
        show ¬ 56 ≤ i by omega, hi]
    · simp [show ¬ i < 8 by omega, show ¬ i < 16 by omega, show 16 ≤ i by omega, show i < 24 by omega,
        show ¬ 24 ≤ i by omega, show ¬ 32 ≤ i by omega, show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega,
        show ¬ 56 ≤ i by omega, hi]
    · simp [show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega, show 24 ≤ i by omega,
        show i < 32 by omega, show ¬ 32 ≤ i by omega, show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega,
        show ¬ 56 ≤ i by omega, hi]
    · simp [show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega, show ¬ i < 32 by omega,
        show 32 ≤ i by omega, show i < 40 by omega, show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega,
        show ¬ 56 ≤ i by omega, hi]
    · simp [show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega, show ¬ i < 32 by omega,
        show ¬ i < 40 by omega, show 40 ≤ i by omega, show i < 48 by omega, show ¬ 48 ≤ i by omega,
        show ¬ 56 ≤ i by omega, hi]
    · simp [show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega, show ¬ i < 32 by omega,
        show ¬ i < 40 by omega, show ¬ i < 48 by omega, show 48 ≤ i by omega, show i < 56 by omega,
        show ¬ 56 ≤ i by omega, hi]
    · simp [show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega, show ¬ i < 32 by omega,
        show ¬ i < 40 by omega, show ¬ i < 48 by omega, show ¬ i < 56 by omega, show 56 ≤ i by omega, hi]
  · have htb : w.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, htb]

theorem placed_wordBytes (w : UInt64) (k j : Nat) :
    placed (wordBytes w) (8 * k) j = if j = k then w else 0 := by
  have hd : ∀ i < 8, (8 * k + i) / 8 = k ∧ (8 * k + i) % 8 = i := fun i hi => by omega
  simp only [wordBytes, placed,
    show 8 * k / 8 = k by omega, show 8 * k % 8 = 0 by omega,
    show (8 * k + 1) / 8 = k by omega, show (8 * k + 1) % 8 = 1 by omega,
    show (8 * k + 1 + 1) / 8 = k by omega, show (8 * k + 1 + 1) % 8 = 2 by omega,
    show (8 * k + 1 + 1 + 1) / 8 = k by omega, show (8 * k + 1 + 1 + 1) % 8 = 3 by omega,
    show (8 * k + 1 + 1 + 1 + 1) / 8 = k by omega, show (8 * k + 1 + 1 + 1 + 1) % 8 = 4 by omega,
    show (8 * k + 1 + 1 + 1 + 1 + 1) / 8 = k by omega, show (8 * k + 1 + 1 + 1 + 1 + 1) % 8 = 5 by omega,
    show (8 * k + 1 + 1 + 1 + 1 + 1 + 1) / 8 = k by omega, show (8 * k + 1 + 1 + 1 + 1 + 1 + 1) % 8 = 6 by omega,
    show (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1) / 8 = k by omega, show (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 8 = 7 by omega]
  by_cases hjk : k = j
  · subst hjk
    simp only [↓reduceIte, UInt64.xor_zero]
    rw [← UInt64.xor_assoc, ← UInt64.xor_assoc, ← UInt64.xor_assoc, ← UInt64.xor_assoc,
        ← UInt64.xor_assoc, ← UInt64.xor_assoc]
    exact placed_wordBytes_reassemble w
  · have hkj : ¬ j = k := fun h => hjk h.symm
    simp [hjk, hkj]

theorem placed_wordsBytes (sigma : List UInt64) : ∀ (k j : Nat),
    placed (wordsBytes sigma) (8 * k) j =
      if k ≤ j ∧ j < k + sigma.length then sigma.getD (j - k) 0 else 0 := by
  induction sigma with
  | nil => intro k j; simp [wordsBytes, placed]
  | cons w ws ih =>
    intro k j
    rw [wordsBytes, placed_append, placed_wordBytes]
    have hlen : (wordBytes w).length = 8 := rfl
    rw [hlen, show 8 * k + 8 = 8 * (k + 1) by omega, ih (k + 1) j]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Nat.le_refl, List.length_cons, Nat.sub_self, List.getD_cons_zero]
      have h1 : ¬ (j + 1 ≤ j ∧ j < j + 1 + ws.length) := by omega
      have h2 : j < j + (ws.length + 1) := by omega
      simp [h1, h2]
    · simp only [hjk, ↓reduceIte, UInt64.zero_xor, List.length_cons]
      by_cases hr : k + 1 ≤ j ∧ j < k + 1 + ws.length
      · have hr' : k ≤ j ∧ j < k + (ws.length + 1) := by omega
        have hsub : j - k = (j - (k + 1)) + 1 := by omega
        simp [hr, hr', hsub]
      · have hr' : ¬ (k ≤ j ∧ j < k + (ws.length + 1)) := by omega
        simp [hr, hr']

/-- Word `j` of a duplex call's padded rate block (`|sigma| ≤ 16`): what a lane of `txSrc` xors
into `st[j]` (`(c[j] & dm[j]) ^ pad[j]` for `j < 16`, `pad16` for `j = 16`). -/
def callWord (sigma : List UInt64) (j : Nat) : UInt64 :=
  if j < sigma.length then sigma.getD j 0
  else if j = 16 then (if sigma.length = 16 then (0x30 : UInt64) else 0) ^^^ ((0x80 : UInt64) <<< 56)
  else if j = sigma.length then 0x30
  else 0

/-- **One duplex call, word by word.** For any message block `sigma` of at most `16` words,
`Dsig.Emit.Duplex.call st sigma` equals `keccakP12 (xorWords st (callWord sigma))`: exactly the
state transition each lane of `txSrc` computes. -/
theorem call_eq_xorWords (st : KeccakState) (sigma : List UInt64) (h : sigma.length ≤ 16) :
    Dsig.Emit.Duplex.call st sigma = keccakP12 (xorWords st (callWord sigma)) := by
  unfold Dsig.Emit.Duplex.call
  have hlen : (wordsBytes sigma).length = 8 * sigma.length := Dsig.Emit.Duplex.wordsBytes_length sigma
  have hlt : 0 + (wordsBytes sigma).length < keccakRate := by simp [keccakRate, hlen]; omega
  rw [absorb_noperm _ _ _ hlt]
  simp only [Nat.zero_add, hlen]
  apply congrArg keccakP12
  apply ks_ext
  intro j hj
  simp only [keccakRate, show (136 - 1 : Nat) = 135 from rfl]
  rw [xorByteKs, getLane_xorLane _ _ _ _ (by omega) hj,
      xorByteKs, getLane_xorLane _ _ _ _ (by omega) hj,
      lane_xorBytesFrom _ _ _ (by omega) j hj,
      lane_xorWords _ _ _ hj]
  have hp := placed_wordsBytes sigma 0 j
  simp only [Nat.mul_zero, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero] at hp
  rw [hp]
  have hd1 : (8 * sigma.length) / 8 = sigma.length := by omega
  have hm1 : (8 * sigma.length) % 8 = 0 := by omega
  have hd2 : 135 / 8 = 16 := rfl
  have hm2 : 135 % 8 = 7 := rfl
  rw [hd1, hm1, hd2, hm2]
  have hdom : (Dsig.Emit.Duplex.domain : UInt8).toUInt64 <<< ((0 * 8 : Nat).toUInt64) = (0x30 : UInt64) := rfl
  have htop : (0x80 : UInt8).toUInt64 <<< ((7 * 8 : Nat).toUInt64) = ((0x80 : UInt64) <<< 56) := rfl
  rw [hdom, htop]
  by_cases hj17 : j < 17
  · simp only [hj17, ↓reduceIte, callWord]
    by_cases hjs : j < sigma.length
    · have hne1 : sigma.length ≠ j := by omega
      have hne2 : 16 ≠ j := by omega
      simp [hjs, hne1, hne2]
    · by_cases hj16 : j = 16
      · subst hj16
        by_cases hs16 : sigma.length = 16
        · simp [hs16, UInt64.xor_assoc]
        · simp [hjs, hs16]
      · by_cases hjeq : j = sigma.length
        · subst hjeq
          have hne16 : (16 : Nat) ≠ sigma.length := fun e => hj16 e.symm
          simp [hjs, hj16, hne16]
        · have hne1 : sigma.length ≠ j := fun e => hjeq e.symm
          have hne2 : 16 ≠ j := fun e => hj16 e.symm
          simp [hjs, hj16, hjeq, hne1, hne2]
  · have hns : ¬ j < sigma.length := by omega
    have hne1 : sigma.length ≠ j := by omega
    have hne2 : 16 ≠ j := by omega
    simp [hj17, hns, hne1, hne2]

/-- Lifting `Dsig.Emit.Duplex.call_output_eq_turboShake256`: the `17`-word rate output of a
`txSrc` lane equals the first 136 bytes of `TurboSHAKE256` on the prior padded blocks and `sigma`. -/
theorem call_output_eq_turboShake256_xorWords (pre : List (List UInt64)) (sigma : List UInt64)
    (hpre : ∀ s ∈ pre, s.length ≤ Dsig.Emit.Duplex.blockWords)
    (h : sigma.length ≤ 16) :
    output (keccakP12 (xorWords (chain pre {}) (callWord sigma))) =
      Dsig.Emit.turboShake256List (blocks pre ++ wordsBytes sigma) Dsig.Emit.Duplex.domain keccakRate := by
  rw [← call_eq_xorWords _ _ h]
  exact Dsig.Emit.Duplex.call_output_eq_turboShake256 pre sigma hpre

end PanZk.Zkvm.SemVmTranscript

#assert_std_axioms PanZk.Zkvm.SemVmTranscript.call_eq_xorWords
#assert_std_axioms PanZk.Zkvm.SemVmTranscript.call_output_eq_turboShake256_xorWords
