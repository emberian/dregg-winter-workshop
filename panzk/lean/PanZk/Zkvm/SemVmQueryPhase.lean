import PanZk.Zkvm.SemVmTranscript
import Dsig.Spine.BinPcsPaths

/-! # `PanZk.Zkvm.SemVmQueryPhase` — the `BinPcs` verifier as a `sem_vm` program

`Dsig.Spine.BinPcsVerify.verify` (and `Dsig.Spine.BinPcsPaths.rootFromPaths` for
`OpeningEncoding.canopyPaths`) on one opening over the flipped Phase-F wire (`wire.md` §2–§4):

* Word-duplex transcript (`SemVmTranscript`, `0x30` unframed 16-word blocks, no byte shifts, no
  labels; either `.fresh proto enc` for a bare opening or `.bound enc` resuming from an aligned
  25-word `DuplexState` under `Binding::InProof`).
* Canonical coset domain `X^d0 + span(1, ..., X^(d0 - 1))` (`BinPcsVerify.Subspaces`).
* Addressed Merkle trees at the row's digest width (`SemVmTranscript.digestWords`: `dw` words, `48` or
  `32` bytes, `QpStage.dw`):
  - leaves (`0x1A`): `TurboSHAKE256(fiber_words || le64(((tree & 0xff) << 56) | index), 0x1A, 8 dw)`;
  - internal nodes (`0x1B`): `TurboSHAKE256(left[dw] || right[dw] || tree || level || index, 0x1B, 8 dw)`.
  A digest the transcript absorbs takes `dw` words of the stream; one the program only reads (a
  sibling, a canopy node, the bound root) sits in a slot of three cells, room for the widest
  digest, and a queue item `(index, digest)` in a slot of four cells.
* Two Merkle opening encodings sharing the same commitment and field half:
  - `OpeningEncoding.merged` (encoding `0`): sorted, deduplicated queries (`qSrc`), merged leaf
    chains (`leaf0Src`, `leafSrc`), and queue-based climb (`climbSrc`, proved equivalent to
    `BinPcsVerify.rootFromOpening` in `qrun_iff_rootFromOpening`).
  - `OpeningEncoding.canopyPaths` (encoding `1`): fixed per-stage canopy heap (`canopySrc`,
    `2^c - 1` lanes), fixed `nq` straight-line leaf lanes (`canopyLeaf0Src`, `canopyLeafSrc`), and
    fixed `nq * (h - c)` path-climb lanes (`canopyPathSrc`), proved equivalent to
    `BinPcsPaths.rootFromPaths` in `canopy_iff_rootFromPaths`. No sorting, no deduplication, no
    data-dependent activation counts.
* Final codeword (`fcaSrc`, `fcbSrc`), ring-switching & sum-check field half (`colsSrc`, `wSrc`,
  `frobSrc`, `sigSrc`, `feSrc`, `finSrc`), and 32-byte statement digest (`stmtDigest pre root claims`
  with the `dw`-word `root`, no zero padding). -/

namespace PanZk.Zkvm.SemVmQueryPhase

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmTranscript
open Dsig.Spine.BinPcsVerify (lbl le64 Bytes Subspaces MerkleSuite hashNode climbOne climb climbAll rootFromOpening increasing)
open Dsig.Spine.BinPcsPaths (climbPath pairUp canopyRootAt canopyRoot queryOk rootFromPaths)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.BinField (GF2_64 BinExt320)

set_option autoImplicit false

/-! ## 1. Layout -/

/-- Canopy depth for a tree of height `height` with `queries` sampled queries:
`min(height, ceil(log2 queries))` (`BinPcsParams::canopy_depth`). -/
def canopyDepth (queries height : Nat) : Nat :=
  min height (if queries ≤ 1 then 0 else Nat.log2 (queries - 1) + 1)

/-- A stage: its fold `k`, tree height `h`, canopy depth `canopy`, cumulative shift from stage 0
for later-stage canopy fiber indices (`prevShift`), arena word offset of its root (`rootPos`),
fold-round offset `step`, arena word offsets of its fold challenges `(alpha_j, beta_j)`, and the
words of its Merkle digests (`dw`). -/
structure QpStage where
  k : Nat
  h : Nat
  canopy : Nat
  prevShift : Nat
  rootPos : Nat
  step : Nat
  ab : List (Nat × Nat)
  dw : Nat
  deriving Repr, Inhabited

/-- The query phase's header starts at the cell immediately after the transcript's arena. -/
def qpHdr (ar : TxArena) : Nat := ar.endCell

/-- The statement digest's cell: the even cell after the stage headers (`4 * nStages` cells) and
the `(0, pFC)` cell. -/
def stmtCell (ar : TxArena) (nStages : Nat) : Nat := (qpHdr ar + 4 * nStages + 2) / 2 * 2

/-- A bound (`Binding::InProof`) opening's aligned 25-word `DuplexState`: 13 cells right after
`stmtCell`. -/
def spCell (ar : TxArena) (nStages : Nat) : Nat := stmtCell ar nStages + 2

/-- A bound opening's commitment root: a digest slot of 3 cells right after `spCell`. -/
def boundRootCell (ar : TxArena) (nStages : Nat) : Nat := spCell ar nStages + 13

/-- A bound opening's claims `(z_i, v_i)`: immediately after `boundRootCell`. -/
def boundClaimsCell (ar : TxArena) (nStages : Nat) : Nat := boundRootCell ar nStages + 3

/-- Arena word offsets of all challenges named `name`, in order. -/
def chalWordPos (p : TxPlan) (name : String) : List Nat :=
  (p.chals.filter (·.name == name)).map fun c => p.arena.oBase + 18 * c.squeeze + c.word

/-- The stages of row `r` over the transcript's plan `p`. -/
def qpStages (r : Row) (p : TxPlan) : List QpStage :=
  let nStages := r.folds.length
  let root0 := if p.isBound then 2 * boundRootCell p.arena nStages else p.offsets.rootPos.getD 0
  let roots := root0 :: p.offsets.innerRoots
  let d0 := r.shape.d0
  let as := chalWordPos p "alpha_j"
  let bs := chalWordPos p "beta_j"
  (List.range nStages).map fun i =>
    let k := r.folds.getD i 0
    let step := (r.folds.take i).foldl (· + ·) 0
    let h := d0 - (step + k)
    let c := canopyDepth r.queries h
    let prevShift := if i = 0 then 0 else ((r.folds.drop 1).take (i - 1)).foldl (· + ·) 0
    ⟨k, h, c, prevShift, roots.getD i 0, step,
      (List.range k).map fun l => (as.getD (step + l) 0, bs.getD (step + l) 0), digestWords r⟩

/-- Which checks the program makes (all enabled by default; tests disable one at a time to show
that each refusal comes from its own check). -/
structure QpChecks where
  leaf : Bool := true
  climb : Bool := true
  canopy : Bool := true
  count : Bool := true
  sib : Bool := true
  nonce : Bool := true
  fold : Bool := true
  fcw : Bool := true
  fci : Bool := true
  comb : Bool := true
  frob : Bool := true
  wsum : Bool := true
  sig : Bool := true
  fe : Bool := true
  cols : Bool := true
  sumcheck : Bool := true
  query : Bool := true
  deriving DecidableEq, Repr

/-! ## 2. Word-aligned pieces and addressed Merkle hashing -/

/-- The `2 n` words of cells `c .. c + n - 1` (`c` a value), read under `en`. -/
def readCells (en c n : Nat) : SP (List Nat) := do
  let mut out : List Nat := []
  for i in List.range n do
    let ad ← if i = 0 then pure c else SP.addK c (BitVec.ofNat 64 i)
    let (x, y) ← SP.consRead en ad
    out := out ++ [x, y]
  return out

/-- A mask: some word of `xs` differs from its partner in `ys`. -/
def neqWords (xs ys : List Nat) : SP Nat := do
  let z ← SP.const 0#64
  let ds ← (xs.zip ys).mapM fun (x, y) => SP.xor x y
  let acc ← ds.foldlM (fun a d => SP.or a d) z
  SP.neZero acc

def orAll (xs : List Nat) : SP Nat := do
  let z ← SP.const 0#64
  xs.foldlM (fun a d => SP.or a d) z

/-- `base + 3 i` (slots of 3 cells: 5-word field values or digests of at most six words). -/
def idx3 (base i : Nat) : SP Nat := do
  let i2 ← SP.shl i 1
  let i3 ← SP.add i2 i
  SP.add base i3

def addC (x k : Nat) : SP Nat := if k = 0 then pure x else SP.addK x (BitVec.ofNat 64 k)

/-- `TurboSHAKE256` sponge over the whole words `m` with domain byte `dom`: returns the 25-word
output state. -/
def spongeState (m : List Nat) (dom : UInt8) : SP (List Nat) := do
  let z ← SP.const 0#64
  let nw := m.length
  let nb := nw / 17 + 1
  let mut st : List Nat := List.replicate 25 z
  for b in List.range nb do
    let mut blk : List Nat := (List.range 17).map fun i => m.getD (17 * b + i) z
    if b + 1 = nb then
      let pw := nw % 17
      let padv : Nat := dom.toNat + (if pw = 16 then 0x80 * 2 ^ 56 else 0)
      let c ← SP.const (BitVec.ofNat 64 padv)
      let x ← SP.xor (blk.getD pw z) c
      blk := blk.set pw x
      if pw ≠ 16 then
        let c8 ← SP.const 0x8000000000000000#64
        let y ← SP.xor (blk.getD 16 z) c8
        blk := blk.set 16 y
    let mut inp : List Nat := []
    for i in List.range 25 do
      if i < 17 then
        if b = 0 then inp := inp ++ [blk.getD i z]
        else
          let x ← SP.xor (st.getD i z) (blk.getD i z)
          inp := inp ++ [x]
      else inp := inp ++ [st.getD i z]
    st ← SP.perm inp
  return st

/-- The cells a digest of `dw` words takes, and those of a queue item `(index, digest)`. -/
def dCells (dw : Nat) : Nat := (dw + 1) / 2
def qCells (dw : Nat) : Nat := (dw + 2) / 2

/-- The `dw`-word (`8 dw`-byte) digest of `spongeState`: no partial-word masking. -/
def spongeWords (dw : Nat) (m : List Nat) (dom : UInt8) : SP (List Nat) := do
  let st ← spongeState m dom
  return st.take dw

/-- The 1-word trailing leaf address `((tree & 0xff) << 56) | q` (`q < 2^56`). -/
def leafAddrWord (tree q : Nat) : SP Nat :=
  if tree % 256 = 0 then pure q
  else do
    let c ← SP.const (BitVec.ofNat 64 ((tree % 256) <<< 56))
    SP.xor c q

/-- Addressed internal Merkle node (`0x1B`) of `dw ≤ 6` words:
`s[0..dw] = l`, `s[dw..2 dw] = r`, `s[2 dw] = tree`, `s[2 dw + 1] = lvl`, `s[2 dw + 2] = idx`,
`s[2 dw + 3] = 0x1B`, `s[16] = 0x80 << 56`, the other words `0`; one permutation, `dw` output words. -/
def nodeHash (dw tree lvl idx : Nat) (l r : List Nat) : SP (List Nat) := do
  let dom ← SP.const 0x1B#64
  let last ← SP.const 0x8000000000000000#64
  let z ← SP.const 0#64
  let out ← SP.perm (l.take dw ++ r.take dw ++ [tree, lvl, idx, dom] ++ List.replicate (12 - 2 * dw) z ++
    [last] ++ List.replicate 8 z)
  return out.take dw

/-- The `n` arena words starting at compile-time word offset `w0`, read under `en` (no byte shifts). -/
def arenaWordsAt (en w0 n : Nat) : SP (List Nat) := do
  let off := w0 % 2
  let cb ← SP.const (BitVec.ofNat 64 (w0 / 2))
  let ws ← readCells en cb ((off + n + 1) / 2)
  return (ws.drop off).take n

/-- The `n` arena words starting at dynamic word offset `wa`, read under `en` (no byte shifts). -/
def arenaWordsDyn (en wa n : Nat) (par : Option Nat := none) : SP (List Nat) := do
  let z ← SP.const 0#64
  let ca ← SP.shr wa 1
  let cells := match par with | some 0 => (n + 1) / 2 | _ => (n + 2) / 2
  let ws ← readCells en ca cells
  match par with
  | some p => return (ws.drop p).take n
  | none => (List.range n).mapM fun i => SP.mux wa (ws.getD (i + 1) z) (ws.getD i z)

/-- A `dw`-word digest at compile-time arena word offset `w0`, read under `en`. -/
def streamDigest (dw en w0 : Nat) : SP (List Nat) := arenaWordsAt en w0 dw

/-- A `GF(2^320)` element (5 words) at compile-time arena word offset `w0`, read under `en`. -/
def streamExt (en w0 : Nat) : SP Nat := do
  let ws ← arenaWordsAt en w0 5
  SP.extFromWords ws

/-- A `GF(2^64)` element as a constant field value (`ofLimb0`). -/
def gfE (c : GF2_64) : BinExt320 := BinExt320.ofWords c.val 0 0 0 0

/-- **`foldFiber`** on the canonical coset domain (`Subspaces`): `tws[st] = (offset, basis)`.
`cx = twiddle tws st u` and `cy = point tws (st + 1) u` already carry the step offsets; `lin m`
adds the `q`-dependent linear part from the step's basis. -/
def foldSP (tws : Subspaces) (step k h q : Nat) (ab : List (Nat × Nat)) (syms : List Nat) :
    SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let bs ← (List.range h).mapM fun i => do
    let sh ← if i = 0 then pure q else SP.shr q i.toUInt8
    let b ← SP.and sh one
    SP.extFromWords [b, z, z, z, z]
  let lin := fun (m : Nat) (basis : List GF2_64) => (List.range h).filterMap fun i =>
    let c := basis.getD (i + m) (GF2_64.ofNat 0)
    if c.val = 0 then none else some (bs.getD i 0, 0, gfE c)
  let mut cur := syms
  for loc in List.range k do
    let st := step + loc
    let m := k - 1 - loc
    let (a, b) := ab.getD loc (0, 0)
    let tb := (tws.getD st (GF2_64.ofNat 0, [])).2
    let pb := GF2_64.ofNat 1 :: (tws.getD (st + 1) (GF2_64.ofNat 0, [])).2
    let yq ← SP.extLinC 0 (lin m pb)
    let byq ← SP.extMul b yq
    let mut nxt : List Nat := []
    for u in List.range (cur.length / 2) do
      let cx := Dsig.Spine.BinPcsVerify.twiddle tws st u
      let cy := Dsig.Spine.BinPcsVerify.point tws (st + 1) u
      let coef ← SP.extLinC (gfE cx) (lin m tb ++ [(a, 0, 1), (byq, 0, 1), (b, 0, gfE cy)])
      let lo := cur.getD (2 * u) 0
      let sum ← SP.extAdd lo (cur.getD (2 * u + 1) 0)
      let pr ← SP.extMul coef sum
      let v ← SP.extAdd lo pr
      nxt := nxt ++ [v]
    cur := nxt
  return cur.headD 0

/-- The stage's fold challenges as field values, read from `O`. -/
def stageChals (en : Nat) (st : QpStage) : SP (List (Nat × Nat)) :=
  st.ab.mapM fun (pa, pb) => do
    let a ← streamExt en pa
    let b ← streamExt en pb
    return (a, b)

/-- A mask, set when the field value `f` is not the five words at cell `pF + 3 i`. -/
def foldBad (pF i f : Nat) : SP Nat := do
  let one ← SP.const 1#64
  let fa ← idx3 pF i
  let fw ← readCells one fa 3
  let ws ← SP.extToWords f
  neqWords (fw.take 5) ws

/-! ## 3. Query-phase regions: `OpeningEncoding.merged` -/

/-- Stage `0`'s leaf lane `j` of `K = arg1` (region `o + 3`, merged encoding): hashes `fib ++ [q]`
under `0x1A` (`dw` words), checks queue item `j` = `(2^h + q, d)` (`1 + dw` words of a 4-cell slot),
and checks the fiber's fold against `F[j]` (or `FC[q]` when `last`). -/
def leaf0Prog (ar : TxArena) (tws : Subspaces) (st : QpStage) (last : Bool) (ck : QpChecks) (o : Nat := 0) :
    SP Nat := do
  let one ← SP.const 1#64
  let selfId ← SP.const (BitVec.ofNat 64 (o + 3))
  let z ← SP.const 0#64
  let j ← SP.arg0
  let kk ← SP.arg1
  let pSym ← SP.carryIn 0
  let pQ ← SP.carryIn 1
  let pF ← SP.carryIn 2
  let sa ← SP.addK j (BitVec.ofNat 64 ar.sCell)
  let (q, _) ← SP.consRead one sa
  let off ← SP.shl j (st.k - 1).toUInt8
  let fc ← SP.add pSym off
  let fib ← readCells one fc (2 ^ (st.k - 1))
  let addr ← leafAddrWord 0 q
  let d ← spongeWords st.dw (fib ++ [addr]) 0x1A
  let n ← SP.addK q (BitVec.ofNat 64 (2 ^ st.h))
  let qo ← SP.shl j 2
  let qc ← SP.add pQ qo
  let item ← readCells one qc (qCells st.dw)
  let bad ← neqWords (item.take (st.dw + 1)) (n :: d)
  let chs ← stageChals one st
  let syms ← fib.mapM fun w => SP.extFromWords [w, z, z, z, z]
  let f ← foldSP tws st.step st.k st.h q chs syms
  let badF ← foldBad pF (if last then q else j) f
  let bads ← orAll ((if ck.leaf then [bad] else []) ++ (if ck.fold then [badF] else []))
  SP.trapIf bads
  let j1 ← SP.addK j 1#64
  let more ← SP.ltu j1 kk
  let r ← SP.callNext more selfId j1 kk [pSym, pQ, pF]
  SP.mux more r j1

def leaf0Src (ar : TxArena) (tws : Subspaces) (st : QpStage) (last : Bool) (ck : QpChecks) (o : Nat := 0) :
    SemSrc := SP.regionC (o + 3) "binpcs_leaf0" 1 3 (leaf0Prog ar tws st last ck o)

/-- A later stage's leaf lane `j` (region `rid`, merged encoding, stage `tree`):
rebuilds the fiber from `F` and sent symbols, hashes `syms ++ [leafAddr s q]` under `0x1A`
(`dw` words), checks queue item `j` = `(2^h + q, d)`, and checks the fold. -/
def leafProg (rid tree : Nat) (tws : Subspaces) (st : QpStage) (last : Bool) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let z ← SP.const 0#64
  let j ← SP.arg0
  let kp ← SP.arg1
  let pp0 ← SP.carryIn 0
  let ep0 ← SP.carryIn 1
  let pPrev ← SP.carryIn 2
  let pF ← SP.carryIn 3
  let pL ← SP.carryIn 4
  let pExt ← SP.carryIn 5
  let pQ ← SP.carryIn 6
  let nExt ← SP.carryIn 7
  let pFo ← SP.carryIn 8
  let a0 ← SP.add pPrev pp0
  let (a, _) ← SP.consRead one a0
  let q ← SP.shr a st.k.toUInt8
  let la ← SP.add pL j
  let (lq, _) ← SP.consRead one la
  let badL ← neqWords [lq] [q]
  let qk ← SP.shl q st.k.toUInt8
  let ext2 ← SP.shl pExt 1
  let mut pp := pp0
  let mut ep := ep0
  let mut syms : List Nat := []
  for t in List.range (2 ^ st.k) do
    let pos ← if t = 0 then pure qk else SP.addK qk (BitVec.ofNat 64 t)
    let inr ← SP.ltu pp kp
    let pa ← SP.add pPrev pp
    let (pv, _) ← SP.consRead inr pa
    let hit0 ← SP.eq pv pos
    let hit ← SP.and inr hit0
    let miss ← SP.not hit
    let fa ← idx3 pF pp
    let fw ← readCells hit fa 3
    let ep4 ← SP.shl ep 2
    let ep5 ← SP.add ep4 ep
    let wa ← SP.add ext2 ep5
    let ew ← arenaWordsDyn miss wa 5
    let sym ← (List.range 5).mapM fun i => SP.mux hit (fw.getD i z) (ew.getD i z)
    syms := syms ++ sym
    pp ← SP.sub pp hit
    ep ← SP.sub ep miss
  let addr ← leafAddrWord tree q
  let d ← spongeWords st.dw (syms ++ [addr]) 0x1A
  let n ← SP.addK q (BitVec.ofNat 64 (2 ^ st.h))
  let qo ← SP.shl j 2
  let qc ← SP.add pQ qo
  let item ← readCells one qc (qCells st.dw)
  let badQ ← neqWords (item.take (st.dw + 1)) (n :: d)
  let more ← SP.ltu pp kp
  let fin ← SP.not more
  let badE0 ← neqWords [ep] [nExt]
  let badE ← SP.and badE0 fin
  let chs ← stageChals one st
  let fs ← (List.range (2 ^ st.k)).mapM fun t => SP.extFromWords ((syms.drop (5 * t)).take 5)
  let f ← foldSP tws st.step st.k st.h q chs fs
  let badF ← foldBad pFo (if last then q else j) f
  let bad ← orAll ((if ck.leaf then [badL, badQ] else []) ++ (if ck.count then [badE] else []) ++
    (if ck.fold then [badF] else []))
  SP.trapIf bad
  let j1 ← SP.addK j 1#64
  let r ← SP.callNext more selfId j1 kp [pp, ep, pPrev, pF, pL, pExt, pQ, nExt, pFo]
  SP.mux more r j1

def leafSrc (rid tree : Nat) (tws : Subspaces) (st : QpStage) (last : Bool) (ck : QpChecks) : SemSrc :=
  SP.regionC rid s!"binpcs_leaf{tree}" 1 9 (leafProg rid tree tws st last ck)

/-- A climb lane (region `rid`, merged encoding, stage `tree`): `hp = arg0`, `tp = arg1`,
carried `sp, pQ, pSib, nsib, lvl, half` (initial `lvl = 1, half = 2^(h - 1)`). Whenever
`parent = n / 2 < half`, the queue has advanced to the next tree level (`curLvl = lvl + 1`,
`curHalf = half / 2`), and horizontal index is `idx = parent - curHalf`. Siblings are `dw` words
(in the 3-cell slot at `pSib + 3 * sp`), hashed with `nodeHash dw tree curLvl idx l r`. -/
def climbProg (rid tree : Nat) (st : QpStage) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let treeC ← SP.const (BitVec.ofNat 64 tree)
  let z ← SP.const 0#64
  let hp ← SP.arg0
  let tp ← SP.arg1
  let sp ← SP.carryIn 0
  let pQ ← SP.carryIn 1
  let pSib ← SP.carryIn 2
  let nsib ← SP.carryIn 3
  let lvl ← SP.carryIn 4
  let half ← SP.carryIn 5
  let h4 ← SP.shl hp 2
  let ha ← SP.add pQ h4
  let a ← readCells one ha (qCells st.dw)
  let hp1 ← SP.addK hp 1#64
  let hasB ← SP.ltu hp1 tp
  let hb ← SP.addK ha 4#64
  let b ← readCells hasB hb (qCells st.dw)
  let n := a.getD 0 z
  let n1 ← SP.xor n one
  let same ← SP.eq (b.getD 0 z) n1
  let merge ← SP.and hasB same
  let single ← SP.not merge
  let sOk ← SP.ltu sp nsib
  let nsOk ← SP.not sOk
  let badS1 ← SP.and single nsOk
  let sa ← idx3 pSib sp
  let s ← readCells single sa (dCells st.dw)
  let odd ← SP.bit0 n
  let ad := (a.drop 1).take st.dw
  let bd := (b.drop 1).take st.dw
  let sd := s.take st.dw
  let l ← (List.range st.dw).mapM fun i => do
    let x ← SP.mux odd (sd.getD i z) (ad.getD i z)
    SP.mux merge (ad.getD i z) x
  let r ← (List.range st.dw).mapM fun i => do
    let x ← SP.mux odd (ad.getD i z) (sd.getD i z)
    SP.mux merge (bd.getD i z) x
  let on ← SP.shr n 1
  let upLvl ← SP.ltu on half
  let lvl1 ← SP.addK lvl 1#64
  let half2 ← SP.shr half 1
  let curLvl ← SP.mux upLvl lvl1 lvl
  let curHalf ← SP.mux upLvl half2 half
  let idx ← SP.sub on curHalf
  let out ← nodeHash st.dw treeC curLvl idx l r
  let t4 ← SP.shl tp 2
  let ta ← SP.add pQ t4
  let t ← readCells one ta (qCells st.dw)
  let badT ← neqWords (t.take (st.dw + 1)) (on :: out)
  let fin ← SP.eq on one
  let more ← SP.not fin
  let hpn ← SP.sub hp1 merge
  let spn ← SP.sub sp single
  let tp1 ← SP.addK tp 1#64
  let root ← streamDigest st.dw fin st.rootPos
  let badR ← neqWords root out
  let badN ← neqWords [spn] [nsib]
  let badF0 ← SP.or badR (if ck.sib then badN else z)
  let badF ← SP.and badF0 fin
  let bad ← orAll ([badS1, badF] ++ (if ck.climb then [badT] else []))
  SP.trapIf bad
  let rr ← SP.callNext more selfId hpn tp1 [spn, pQ, pSib, nsib, curLvl, curHalf]
  SP.mux more rr one

def climbSrc (rid tree : Nat) (st : QpStage) (ck : QpChecks) : SemSrc :=
  SP.regionC rid s!"binpcs_climb{tree}" 1 6 (climbProg rid tree st ck)

/-! ## 3b. Query-phase regions: `OpeningEncoding.canopyPaths` -/

/-- Canopy heap verifier (stage `tree`, canopy depth `c > 0`, `2^c - 1` fixed lanes):
`node = arg0` (`1 .. 2^c - 1`), `lim = arg1` (`2^c`), carried `[pCan, lvl, half]` (initial
`lvl = h, half = 1`). Checks `heap[node] = hashNode tree curLvl idx heap[2*node] heap[2*node+1]`
and, at `node = 1`, `heap[1] = root`. -/
def canopySrc (rid tree : Nat) (st : QpStage) (ck : QpChecks) : SemSrc :=
    SP.regionC rid s!"binpcs_canopy{tree}" 1 3 do
  let one ← SP.const 1#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let treeC ← SP.const (BitVec.ofNat 64 tree)
  let z ← SP.const 0#64
  let node ← SP.arg0
  let lim ← SP.arg1
  let pCan ← SP.carryIn 0
  let lvl ← SP.carryIn 1
  let half ← SP.carryIn 2
  let half2 ← SP.shl half 1
  let dropLvl ← SP.eq node half2
  let lvlPrev ← SP.subK lvl 1#64
  let curLvl ← SP.mux dropLvl lvlPrev lvl
  let curHalf ← SP.mux dropLvl half2 half
  let idx ← SP.sub node curHalf
  let lNode ← SP.shl node 1
  let rNode ← SP.addK lNode 1#64
  let exp ← readCells one (← idx3 pCan node) (dCells st.dw)
  let l ← readCells one (← idx3 pCan lNode) (dCells st.dw)
  let r ← readCells one (← idx3 pCan rNode) (dCells st.dw)
  let out ← nodeHash st.dw treeC curLvl idx l r
  let badN ← neqWords exp out
  let isRoot ← SP.eq node one
  let root ← streamDigest st.dw isRoot st.rootPos
  let badR0 ← neqWords root out
  let badR ← SP.and badR0 isRoot
  let bad ← SP.or badN badR
  SP.trapIf (if ck.canopy then bad else z)
  let node1 ← SP.addK node 1#64
  let more ← SP.ltu node1 lim
  let rr ← SP.callNext more selfId node1 lim [pCan, curLvl, curHalf]
  SP.mux more rr one

/-- Canopy path climber (stage `tree`, `pathLen = h - c > 0`, `nq * pathLen` fixed lanes):
`step = arg0` (`0 .. pathLen - 1`), `j = arg1`, carried `[curIdx, cur[0..dw], sibCell, pCan]`.
Climbs one sibling per lane via `nodeHash dw tree (step + 1) (curIdx >> 1)` and on the final step
checks equality with `heap[2^c + (curIdx >> 1)]`. -/
def canopyPathSrc (rid tree : Nat) (st : QpStage) (ck : QpChecks) : SemSrc :=
    SP.regionC rid s!"binpcs_cpath{tree}" 1 (st.dw + 3) do
  let one ← SP.const 1#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let treeC ← SP.const (BitVec.ofNat 64 tree)
  let z ← SP.const 0#64
  let step ← SP.arg0
  let j ← SP.arg1
  let curIdx ← SP.carryIn 0
  let cur ← (List.range st.dw).mapM fun i => SP.carryIn (1 + i)
  let sibCell ← SP.carryIn (st.dw + 1)
  let pCan ← SP.carryIn (st.dw + 2)
  let sib ← readCells one sibCell (dCells st.dw)
  let odd ← SP.bit0 curIdx
  let l ← (List.range st.dw).mapM fun i => SP.mux odd (sib.getD i z) (cur.getD i z)
  let r ← (List.range st.dw).mapM fun i => SP.mux odd (cur.getD i z) (sib.getD i z)
  let step1 ← SP.addK step 1#64
  let parentIdx ← SP.shr curIdx 1
  let nxt ← nodeHash st.dw treeC step1 parentIdx l r
  let pathLen := st.h - st.canopy
  let plC ← SP.const (BitVec.ofNat 64 pathLen)
  let more ← SP.ltu step1 plC
  let fin ← SP.not more
  let canSlot ← SP.addK parentIdx (BitVec.ofNat 64 (2 ^ st.canopy))
  let canCell ← idx3 pCan canSlot
  let exp ← readCells fin canCell (dCells st.dw)
  let bad0 ← neqWords exp nxt
  let bad ← SP.and bad0 fin
  SP.trapIf (if ck.climb then bad else z)
  let sibNext ← SP.addK sibCell 3#64
  let rr ← SP.callNext more selfId step1 j ([parentIdx] ++ nxt ++ [sibNext, pCan])
  SP.mux more rr one

/-- Stage `0`'s canopy leaf lane `j` of `nq` (fixed `nq` lanes): reads drawn query `q = ar.qW[j]`,
base fiber of `2^k` words from `baseCell`, computes leaf digest `spongeWords dw (fib ++ [q]) 0x1A`,
verifies the path (via `pathId`, or directly against `heap[2^c + q]` when `pathLen = 0`), and
checks the fiber's fold against `F[j]` (or `FC[q]` when `last`). -/
def canopyLeaf0Src (rid : Nat) (pathId : Option Nat) (ar : TxArena) (tws : Subspaces) (st : QpStage)
    (last : Bool) (ck : QpChecks) : SemSrc :=
    SP.regionC rid "binpcs_cleaf0" 1 4 do
  let one ← SP.const 1#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let z ← SP.const 0#64
  let j ← SP.arg0
  let nq ← SP.arg1
  let baseCell ← SP.carryIn 0
  let sibCell ← SP.carryIn 1
  let pCan ← SP.carryIn 2
  let pF ← SP.carryIn 3
  let q ← readWord one ar.qW j
  let fib ← readCells one baseCell (2 ^ (st.k - 1))
  let d ← spongeWords st.dw (fib ++ [q]) 0x1A
  let pathLen := st.h - st.canopy
  let badL ← match pathId with
    | some pid => do
      let pidC ← SP.const (BitVec.ofNat 64 pid)
      let _ ← SP.callC one pidC z j ([q] ++ d ++ [sibCell, pCan])
      pure z
    | none => do
      let canSlot ← SP.addK q (BitVec.ofNat 64 (2 ^ st.canopy))
      let canCell ← idx3 pCan canSlot
      let exp ← readCells one canCell (dCells st.dw)
      neqWords exp d
  let chs ← stageChals one st
  let syms ← fib.mapM fun w => SP.extFromWords [w, z, z, z, z]
  let f ← foldSP tws st.step st.k st.h q chs syms
  let badF ← foldBad pF (if last then q else j) f
  let bads ← orAll ((if ck.leaf then [badL] else []) ++ (if ck.fold then [badF] else []))
  SP.trapIf bads
  let j1 ← SP.addK j 1#64
  let more ← SP.ltu j1 nq
  let baseNext ← SP.addK baseCell (BitVec.ofNat 64 (2 ^ (st.k - 1)))
  let sibNext ← addC sibCell (3 * pathLen)
  let rr ← SP.callNext more selfId j1 nq [baseNext, sibNext, pCan, pF]
  SP.mux more rr j1

/-- A later stage's canopy leaf lane `j` of `nq` (stage `tree > 0`, fixed `nq` lanes): derives
`qPrev = ar.qW[j] >> prevShift`, `q = qPrev >> k`, `folded = qPrev & (2^k - 1)`, splices
`F_{s-1}[j]` at `folded` among the `2^k - 1` sent symbols at `extWord`, hashes
`syms ++ [leafAddr tree q]`, verifies the path (via `pathId` or directly against `heap[2^c + q]`),
and checks the fold against `F_s[j]` (or `FC[q]` when `last`). -/
def canopyLeafSrc (rid tree : Nat) (pathId : Option Nat) (ar : TxArena) (tws : Subspaces)
    (st : QpStage) (last : Bool) (ck : QpChecks) : SemSrc :=
    SP.regionC rid s!"binpcs_cleaf{tree}" 1 5 do
  let one ← SP.const 1#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let z ← SP.const 0#64
  let j ← SP.arg0
  let nq ← SP.arg1
  let extWord ← SP.carryIn 0
  let sibCell ← SP.carryIn 1
  let pCan ← SP.carryIn 2
  let pFprev ← SP.carryIn 3
  let pFo ← SP.carryIn 4
  let q0 ← readWord one ar.qW j
  let qPrev ← if st.prevShift = 0 then pure q0 else SP.shr q0 st.prevShift.toUInt8
  let q ← SP.shr qPrev st.k.toUInt8
  let maskK ← SP.const (BitVec.ofNat 64 (2 ^ st.k - 1))
  let folded ← SP.and qPrev maskK
  let w := 2 ^ st.k
  let nSent := w - 1
  let extWs ← arenaWordsDyn one extWord (5 * nSent)
  let prevFold ← readCells one (← idx3 pFprev j) 3
  let mut syms : List Nat := []
  for t in List.range w do
    let tc ← SP.const (BitVec.ofNat 64 t)
    let isEq ← SP.eq tc folded
    let sym ← if t = 0 then
      (List.range 5).mapM fun i => SP.mux isEq (prevFold.getD i z) (extWs.getD i z)
    else if t + 1 = w then
      (List.range 5).mapM fun i => SP.mux isEq (prevFold.getD i z) (extWs.getD (5 * (nSent - 1) + i) z)
    else do
      let isLt ← SP.ltu tc folded
      (List.range 5).mapM fun i => do
        let e ← SP.mux isLt (extWs.getD (5 * t + i) z) (extWs.getD (5 * (t - 1) + i) z)
        SP.mux isEq (prevFold.getD i z) e
    syms := syms ++ sym
  let addr ← leafAddrWord tree q
  let d ← spongeWords st.dw (syms ++ [addr]) 0x1A
  let pathLen := st.h - st.canopy
  let badL ← match pathId with
    | some pid => do
      let pidC ← SP.const (BitVec.ofNat 64 pid)
      let _ ← SP.callC one pidC z j ([q] ++ d ++ [sibCell, pCan])
      pure z
    | none => do
      let canSlot ← SP.addK q (BitVec.ofNat 64 (2 ^ st.canopy))
      let canCell ← idx3 pCan canSlot
      let exp ← readCells one canCell (dCells st.dw)
      neqWords exp d
  let chs ← stageChals one st
  let fs ← (List.range w).mapM fun t => SP.extFromWords ((syms.drop (5 * t)).take 5)
  let f ← foldSP tws st.step st.k st.h q chs fs
  let badF ← foldBad pFo (if last then q else j) f
  let bads ← orAll ((if ck.leaf then [badL] else []) ++ (if ck.fold then [badF] else []))
  SP.trapIf bads
  let j1 ← SP.addK j 1#64
  let more ← SP.ltu j1 nq
  let extNext ← SP.addK extWord (BitVec.ofNat 64 (5 * nSent))
  let sibNext ← addC sibCell (3 * pathLen)
  let rr ← SP.callNext more selfId j1 nq [extNext, sibNext, pCan, pFprev, pFo]
  SP.mux more rr j1

/-! ## 4. The final codeword and the field half (word-aligned) -/

/-- The final polynomial's shape for the codeword (`finPos` is an arena word offset). -/
structure FcShape where
  fv : Nat
  lir : Nat
  tf : Nat
  finPos : Nat
  deriving Repr

def fcShape (r : Row) (p : TxPlan) : FcShape :=
  ⟨r.finalVars, r.logInvRate, r.shape.totalFolds, p.offsets.finalPos⟩

def FcShape.vars (fs : FcShape) : Nat := fs.fv + 1
def FcShape.cb (fs : FcShape) : Nat := fs.lir - 1
def FcShape.la (fs : FcShape) : Nat := fs.vars / 2
def FcShape.lb (fs : FcShape) : Nat := fs.vars - fs.la

/-- Advice past the codeword table, in cells from `pFC`. -/
structure AdvLay where
  nfc : Nat
  K : Nat
  deriving Repr

def AdvLay.i1 (a : AdvLay) : Nat := 3 * a.nfc
def AdvLay.comb (a : AdvLay) : Nat := 6 * a.nfc
def AdvLay.sTab (a : AdvLay) : Nat := a.comb + 192 * a.K
def AdvLay.tTab (a : AdvLay) : Nat := a.sTab + 192
def AdvLay.w (a : AdvLay) : Nat := a.tTab + 36
def AdvLay.sig (a : AdvLay) : Nat := a.w + 3 * a.K
def AdvLay.fe (a : AdvLay) : Nat := a.sig + 3

def readVal (en c : Nat) : SP Nat := do
  let ws ← readCells en c 3
  SP.extFromWords (ws.take 5)

def valBad (en c f : Nat) : SP Nat := do
  let ws ← readCells en c 3
  let fw ← SP.extToWords f
  neqWords (ws.take 5) fw

def bitE (x i : Nat) : SP Nat := do
  let z ← SP.const 0#64
  let one ← SP.const 1#64
  let s ← if i = 0 then pure x else SP.shr x i.toUInt8
  let b ← SP.and s one
  SP.extFromWords [b, z, z, z, z]

def bfly (a o : Nat) (c : GF2_64) (y : Option Nat) : SP (Nat × Nat) := do
  let ts : List (Nat × Nat × BinExt320) := [(a, 0, 1), (o, 0, gfE c)]
  let ts ← match y with
    | none => pure ts
    | some yv => do
      let yo ← SP.extMul yv o
      pure (ts ++ [(yo, 0, 1)])
  let lo ← SP.extLinC 0 ts
  let hi ← SP.extAdd lo o
  return (lo, hi)

def twLin (basis : List GF2_64) (bits : List (Nat × Nat)) : SP (Option Nat) := do
  let ts := bits.filterMap fun (b, pos) =>
    let c := basis.getD pos (GF2_64.ofNat 0)
    if c.val = 0 then none else some (b, 0, gfE c)
  if ts.isEmpty then return none
  let y ← SP.extLinC 0 ts
  return some y

/-- The first final-codeword region's program: lane `λ = (β, g)` runs the first `A` layers of
`finalCodeword` on the coefficients `g + 2^B i` and checks the advice table `i1`. -/
def fcaProg (rid : Nat) (tws : Subspaces) (fs : FcShape) (la : AdvLay) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let lam ← SP.arg0
  let nl ← SP.arg1
  let pFC ← SP.carryIn 0
  let A := fs.la
  let B := fs.lb
  let vars := fs.vars
  let mG ← SP.const (BitVec.ofNat 64 (2 ^ B - 1))
  let g ← SP.and lam mG
  let beta ← SP.shr lam B.toUInt8
  let bbits ← (List.range fs.cb).mapM fun c => bitE beta c
  let g4 ← SP.shl g 2
  let g5 ← SP.add g4 g
  let gz ← SP.isZero g
  let w0 := fs.finPos
  let mut cur : Array Nat := Array.replicate (2 ^ A) 0
  let zeroE ← SP.extConst 0
  for l in List.range (2 ^ A) do
    let rl := Dsig.Spine.BinPcsVerify.bitRev l A
    if l % 2 = 0 then
      let wa ← addC g5 (w0 + 5 * rl * 2 ^ B)
      let v ← arenaWordsDyn one wa 5
      let x ← SP.extFromWords v
      cur := cur.set! l x
    else if l = 1 then
      let v ← arenaWordsAt gz (w0 + 5 * 2 ^ fs.fv) 5
      let x ← SP.extFromWords v
      cur := cur.set! l x
    else
      cur := cur.set! l zeroE
  for L in List.range A do
    let step := fs.tf + (vars - 1 - L)
    let basis := (tws.getD step (GF2_64.ofNat 0, [])).2
    let y ← twLin basis ((List.range fs.cb).map fun c => (bbits.getD c 0, L + c))
    let mut nxt := cur
    for l in List.range (2 ^ A) do
      if (l >>> L) % 2 = 0 then
        let jc := (List.range L).foldl (fun acc k => if (l >>> k) % 2 = 1 then acc + 2 ^ (L - 1 - k) else acc) 0
        let (lo, hi) ← bfly (cur.getD l 0) (cur.getD (l + 2 ^ L) 0) (Dsig.Spine.BinPcsVerify.twiddle tws step jc) y
        nxt := (nxt.set! l lo).set! (l + 2 ^ L) hi
    cur := nxt
  let bv ← SP.shl beta vars.toUInt8
  let base0 ← SP.add bv g
  let ib ← addC pFC la.i1
  let base ← idx3 ib base0
  let mut bads : List Nat := []
  for l in List.range (2 ^ A) do
    let c ← addC base (3 * (Dsig.Spine.BinPcsVerify.bitRev l A * 2 ^ B))
    let b ← valBad one c (cur.getD l 0)
    bads := bads ++ [b]
  let bad ← orAll bads
  SP.trapIf (if ck.fci then bad else z)
  let l1 ← SP.addK lam 1#64
  let more ← SP.ltu l1 nl
  let r ← SP.callNext more selfId l1 nl [pFC]
  SP.mux more r l1

/-- First chain of `finalCodeword` (`A` layers, coset `Subspaces`, word-aligned `finPos`). -/
def fcaSrc (rid : Nat) (tws : Subspaces) (fs : FcShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
  SP.regionC rid "binpcs_fc_a" 1 1 (fcaProg rid tws fs la ck)

/-- The second final-codeword region's program: lane `μ = (β, t)` runs the last `B` layers of
`finalCodeword` on the advice table `i1` and checks the codeword table at `pFC`. -/
def fcbProg (rid : Nat) (tws : Subspaces) (fs : FcShape) (la : AdvLay) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let mu ← SP.arg0
  let nl ← SP.arg1
  let pFC ← SP.carryIn 0
  let A := fs.la
  let B := fs.lb
  let vars := fs.vars
  let beta ← SP.shr mu A.toUInt8
  let bbits ← (List.range fs.cb).mapM fun c => bitE beta c
  let tbits ← (List.range A).mapM fun k => bitE mu (A - 1 - k)
  let mb ← SP.shl mu B.toUInt8
  let ib ← addC pFC la.i1
  let ibase ← idx3 ib mb
  let mut cur : Array Nat := Array.replicate (2 ^ B) 0
  for m in List.range (2 ^ B) do
    let c ← addC ibase (3 * Dsig.Spine.BinPcsVerify.bitRev m B)
    let x ← readVal one c
    cur := cur.set! m x
  for L in (List.range vars).drop A do
    let q := L - A
    let step := fs.tf + (vars - 1 - L)
    let basis := (tws.getD step (GF2_64.ofNat 0, [])).2
    let y ← twLin basis ((List.range A).map (fun k => (tbits.getD k 0, L - 1 - k)) ++
      (List.range fs.cb).map fun c => (bbits.getD c 0, L + c))
    let mut nxt := cur
    for m in List.range (2 ^ B) do
      if (m >>> q) % 2 = 0 then
        let jc := (List.range q).foldl (fun acc k => if (m >>> k) % 2 = 1 then acc + 2 ^ (L - 1 - (A + k)) else acc) 0
        let (lo, hi) ← bfly (cur.getD m 0) (cur.getD (m + 2 ^ q) 0) (Dsig.Spine.BinPcsVerify.twiddle tws step jc) y
        nxt := (nxt.set! m lo).set! (m + 2 ^ q) hi
    cur := nxt
  let fbase ← idx3 pFC mb
  let mut bads : List Nat := []
  for m in List.range (2 ^ B) do
    let c ← addC fbase (3 * Dsig.Spine.BinPcsVerify.bitRev m B)
    let b ← valBad one c (cur.getD m 0)
    bads := bads ++ [b]
  let bad ← orAll bads
  SP.trapIf (if ck.fcw then bad else z)
  let m1 ← SP.addK mu 1#64
  let more ← SP.ltu m1 nl
  let r ← SP.callNext more selfId m1 nl [pFC]
  SP.mux more r m1

/-- Second chain of `finalCodeword` (`B` layers, coset `Subspaces`). -/
def fcbSrc (rid : Nat) (tws : Subspaces) (fs : FcShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
  SP.regionC rid "binpcs_fc_b" 1 1 (fcbProg rid tws fs la ck)

/-- Arena word offsets for `verify`'s field half. -/
structure FdShape where
  K : Nat
  bitVars : Nat
  wv : Nat
  tf : Nat
  fv : Nat
  points : List Nat
  values : List Nat
  lanes : List Nat
  sc : List Nat
  terms : List Nat
  finPos : Nat
  noncePos : Nat
  eta : Nat
  alpha : Nat
  as : List Nat
  bs : List Nat
  rs : List Nat
  deriving Repr

def fdShape (r : Row) (p : TxPlan) : FdShape :=
  let nStages := r.folds.length
  let K := p.offsets.lanes.length
  let (pts, vals) :=
    if p.isBound then
      let base := 2 * boundClaimsCell p.arena nStages
      let stride := 5 * r.bitVars + 5
      ((List.range K).map fun i => base + i * stride,
       (List.range K).map fun i => base + i * stride + 5 * r.bitVars)
    else
      (p.offsets.points, p.offsets.values)
  ⟨K, r.bitVars, r.shape.wordVars, r.shape.totalFolds, r.finalVars,
    pts, vals, p.offsets.lanes, p.offsets.sumcheck, p.offsets.terms,
    p.offsets.finalPos, p.offsets.noncePos,
    (chalWordPos p "eta").headD 0, (chalWordPos p "alpha").headD 0,
    chalWordPos p "alpha_j", chalWordPos p "beta_j", chalWordPos p "r_j"⟩

/-- Word stride between consecutive claims `(point, value)` and consecutive lane blocks. -/
def FdShape.pStride (fd : FdShape) : Nat := 5 * fd.bitVars + 5
def FdShape.lStride (_ : FdShape) : Nat := 320
def FdShape.rp (fd : FdShape) (t : Nat) : Nat :=
  if t < fd.tf then fd.as.getD t 0 else fd.rs.getD (t - fd.tf) 0
def FdShape.fm (fd : FdShape) : Nat := min fd.fv 4

def extNonZero (x : Nat) : SP Nat := do
  let ws ← SP.extToWords x
  let o ← orAll ws
  SP.neZero o

def mleSP (v : List Nat) (rs : List Nat) : SP Nat := do
  let mut cur := v
  for r in rs do
    let mut nxt : List Nat := []
    for j in List.range (cur.length / 2) do
      let a := cur.getD (2 * j) 0
      let s ← SP.extAdd a (cur.getD (2 * j + 1) 0)
      let m ← SP.extMul r s
      let x ← SP.extAdd a m
      nxt := nxt ++ [x]
    cur := nxt
  return cur.headD 0

def transpose64 (a0 : List Nat) : SP (List Nat) := do
  let mut a := a0.toArray
  for (j, m) in [(32, 0x00000000FFFFFFFF), (16, 0x0000FFFF0000FFFF), (8, 0x00FF00FF00FF00FF),
      (4, 0x0F0F0F0F0F0F0F0F), (2, 0x3333333333333333), (1, 0x5555555555555555)] do
    let mc ← SP.const (BitVec.ofNat 64 m)
    for k in List.range 64 do
      if k &&& j = 0 then
        let s ← SP.shr (a.getD k 0) j.toUInt8
        let x ← SP.xor s (a.getD (k + j) 0)
        let t ← SP.and x mc
        let y ← SP.xor (a.getD (k + j) 0) t
        let tl ← SP.shl t j.toUInt8
        let w ← SP.xor (a.getD k 0) tl
        a := (a.set! (k + j) y).set! k w
  return a.toList

def frobTabs (pows : List Nat) (pow64 : List Nat) : SP (List Nat × List Nat) := do
  let dual := Dsig.Spine.BinPcsVerify.dualBasis
  let sTab ← (List.range 64).mapM fun a =>
    SP.extLinC 0 ((List.range 64).map fun u =>
      (pows.getD u 0, 0, gfE (Dsig.Spine.BinPcsVerify.sqIterG a (dual.getD u (GF2_64.ofNat 0)))))
  let y : BinExt320 := BinExt320.ofWords 0 1 0 0 0
  let tTab ← (List.range 5).mapM fun b =>
    let masks := Dsig.Spine.BinPcsVerify.dualYFrob b
    SP.extLinC 0 ((List.range 5).flatMap fun v => (List.range 5).filterMap fun d =>
      if (masks.getD v 0).testBit d then some (pow64.getD v 0, 0, y ^ d) else none)
  return (sTab, tTab)

/-- Row `u` of `frobTabs`' squarings: `d_u^(2^a)` for `a < 64`, each from the one before. -/
def frobSqRows (dual : List GF2_64) : List (List GF2_64) :=
  (List.range 64).map fun u =>
    Dsig.Spine.BinPcsVerify.iterList (Dsig.Spine.BinPcsVerify.sqIterG 1) 64 (dual.getD u (GF2_64.ofNat 0))

/-- `sqIterG a (dual.getD u 0)` read from `frobSqRows` (computed directly outside the table). -/
def frobSqAt (dual : List GF2_64) (rows : List (List GF2_64)) (a u : Nat) : GF2_64 :=
  if a < 64 ∧ u < 64 then (rows.getD u []).getD a (GF2_64.ofNat 0)
  else Dsig.Spine.BinPcsVerify.sqIterG a (dual.getD u (GF2_64.ofNat 0))

theorem iterList_sq_getD : ∀ (n a : Nat) (d z : GF2_64), a < n →
    (Dsig.Spine.BinPcsVerify.iterList (Dsig.Spine.BinPcsVerify.sqIterG 1) n d).getD a z =
      Dsig.Spine.BinPcsVerify.sqIterG a d
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, d, _, _ => rfl
  | n + 1, a + 1, d, z, h => by
    show (Dsig.Spine.BinPcsVerify.iterList (Dsig.Spine.BinPcsVerify.sqIterG 1) n
      (Dsig.Spine.BinPcsVerify.sqIterG 1 d)).getD a z = _
    rw [iterList_sq_getD n a _ z (by omega)]
    rfl

theorem frobSqAt_eq (dual : List GF2_64) (a u : Nat) :
    frobSqAt dual (frobSqRows dual) a u = Dsig.Spine.BinPcsVerify.sqIterG a (dual.getD u (GF2_64.ofNat 0)) := by
  unfold frobSqAt
  split
  · rename_i h
    have hu : (frobSqRows dual).getD u [] =
        Dsig.Spine.BinPcsVerify.iterList (Dsig.Spine.BinPcsVerify.sqIterG 1) 64 (dual.getD u (GF2_64.ofNat 0)) := by
      simp [frobSqRows, List.getD_eq_getElem?_getD, h.2]
    rw [hu, iterList_sq_getD 64 a _ _ h.1]
  · rfl

/-- `frobTabs` with the squarings read from `rows` (`frobSqAt`). -/
def frobTabsWith (dual : List GF2_64) (rows : List (List GF2_64)) (pows : List Nat) (pow64 : List Nat) :
    SP (List Nat × List Nat) := do
  let sTab ← (List.range 64).mapM fun a =>
    SP.extLinC 0 ((List.range 64).map fun u =>
      (pows.getD u 0, 0, gfE (frobSqAt dual rows a u)))
  let y : BinExt320 := BinExt320.ofWords 0 1 0 0 0
  let tTab ← (List.range 5).mapM fun b =>
    let masks := Dsig.Spine.BinPcsVerify.dualYFrob b
    SP.extLinC 0 ((List.range 5).flatMap fun v => (List.range 5).filterMap fun d =>
      if (masks.getD v 0).testBit d then some (pow64.getD v 0, 0, y ^ d) else none)
  return (sTab, tTab)

set_option compiler.extract_closed false in
/-- `frobTabs` as compiled code runs it: each `d_u^(2^a)` from `d_u^(2^(a-1))` (`frobSqRows`,
`64 × 64` squarings, computed once per call and passed to `frobTabsWith`) instead of `a`
squarings from `d_u` (`frobTabs`, `64 × 64 × 63 / 2`). -/
def frobTabsF (pows : List Nat) (pow64 : List Nat) : SP (List Nat × List Nat) :=
  frobTabsWith Dsig.Spine.BinPcsVerify.dualBasis (frobSqRows Dsig.Spine.BinPcsVerify.dualBasis) pows pow64

@[csimp] theorem frobTabs_eq_frobTabsF : @frobTabs = @frobTabsF := by
  funext pows pow64
  simp only [frobTabs, frobTabsF, frobTabsWith, frobSqAt_eq]

#assert_std_axioms frobTabs_eq_frobTabsF

/-- The claims region's program (`colsSrc`). -/
def colsProg (rid wId : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let i ← SP.arg0
  let kk ← SP.arg1
  let pP ← SP.carryIn 0
  let pL ← SP.carryIn 1
  let epw ← (List.range 5).mapM fun t => SP.carryIn (2 + t)
  let pFC ← SP.carryIn 7
  let ep ← SP.extFromWords epw
  let eta ← streamExt one fd.eta
  let pPar := if fd.pStride % 2 == 0 then some (fd.points.headD 0 % 2) else none
  let vPar := if fd.pStride % 2 == 0 then some (fd.values.headD 0 % 2) else none
  let lPar := some (fd.lanes.headD 0 % 2)
  let zw ← arenaWordsDyn one pP (5 * fd.bitVars) pPar
  let zs ← (List.range fd.bitVars).mapM fun t => SP.extFromWords ((zw.drop (5 * t)).take 5)
  let pV ← addC pP (5 * fd.bitVars)
  let vw ← arenaWordsDyn one pV 5 vPar
  let v ← SP.extFromWords vw
  let lw ← arenaWordsDyn one pL 320 lPar
  let le ← (List.range 64).mapM fun u => SP.extFromWords ((lw.drop (5 * u)).take 5)
  let d ← mleSP le (zs.take 6)
  let dv ← SP.extAdd d v
  let badC ← extNonZero dv
  let cb ← addC pFC la.comb
  let i64 ← SP.shl i 6
  let cur ← idx3 cb i64
  let notFirst ← SP.neZero i
  let prev ← SP.subK cur 192#64
  let mut badP : List Nat := []
  for u in List.range 64 do
    let pa ← addC prev (3 * u)
    let pc ← readVal notFirst pa
    let t ← if fd.K = 1 then pure (le.getD u 0) else SP.extMul ep (le.getD u 0)
    let c ← SP.extAdd pc t
    let ca ← addC cur (3 * u)
    let b ← valBad one ca c
    badP := badP ++ [b]
  let wId' ← SP.const (BitVec.ofNat 64 wId)
  let _ ← SP.callC one wId' z i (zw.drop 30 ++ epw ++ [z, z, z, z, z, z, pFC])
  let i1 ← SP.addK i 1#64
  let more ← SP.ltu i1 kk
  let epn ← SP.extMul ep eta
  let epnw ← SP.extToWords epn
  let pPn ← addC pP fd.pStride
  let pLn ← addC pL fd.lStride
  let bad ← orAll ((if ck.cols then [badC] else []) ++ (if ck.comb then badP else []))
  SP.trapIf bad
  let r ← SP.callNext more selfId i1 kk ([pPn, pLn] ++ epnw ++ [pFC])
  SP.mux more r i1

/-- Claims region (`colsOk`, combined lane prefix tables, starts each claim's `W` chain).
`pP` and `pL` are arena word offsets (no byte shifts). -/
def colsSrc (rid wId : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
  SP.regionC rid "binpcs_claims" 1 8 (colsProg rid wId fd la ck)

def wPer : Nat := 8

/-- The weight region's program: a lane sums eight of the 320 terms of `RingFrobCoeffs::eval` and
calls the next lane, or past term 320 checks the sum against the advice `W` cell. -/
def wProg (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let ip ← SP.arg0
  let ci ← SP.arg1
  let wv := fd.wv
  let zf ← (List.range wv).mapM fun t => do
    let ws ← (List.range 5).mapM fun k => SP.carryIn (5 * t + k)
    SP.extFromWords ws
  let wfw ← (List.range 5).mapM fun k => SP.carryIn (5 * wv + k)
  let wf ← SP.extFromWords wfw
  let accw ← (List.range 5).mapM fun k => SP.carryIn (5 * wv + 5 + k)
  let acc0 ← SP.extFromWords accw
  let b ← SP.carryIn (5 * wv + 10)
  let pFC ← SP.carryIn (5 * wv + 11)
  let rp ← (List.range wv).mapM fun t => streamExt one (fd.rp t)
  let m63 ← SP.const 63#64
  let a ← SP.and ip m63
  let sb ← addC pFC la.sTab
  let sa ← idx3 sb a
  let tb ← addC pFC la.tTab
  let ta ← idx3 tb b
  let mut acc := acc0
  for k in List.range wPer do
    let sc ← addC sa (3 * k)
    let s ← readVal one sc
    let tc ← addC ta (3 * k)
    let tv ← readVal one tc
    let mut p ← SP.extLinC 0 [(wf, k, 1)]
    for t in List.range wv do
      let f ← SP.extLinC 1 [(rp.getD t 0, 0, 1), (zf.getD t 0, k, 1)]
      p ← SP.extMul p f
    let st ← SP.extMul s tv
    let term ← SP.extMul st p
    acc ← SP.extAdd acc term
  let ipn ← SP.addK ip (BitVec.ofNat 64 wPer)
  let c320 ← SP.const 320#64
  let more ← SP.ltu ipn c320
  let fin ← SP.not more
  let b4 ← SP.addK b (BitVec.ofNat 64 (wPer % 5))
  let c5 ← SP.const 5#64
  let lt5 ← SP.ltu b4 c5
  let b5 ← SP.sub b4 c5
  let bn ← SP.mux lt5 b4 b5
  let zfn ← (zf.mapM fun x => do
    let y ← SP.extLinC 0 [(x, wPer, 1)]
    SP.extToWords y)
  let wfn ← SP.extLinC 0 [(wf, wPer, 1)]
  let wfnw ← SP.extToWords wfn
  let accnw ← SP.extToWords acc
  let wb ← addC pFC la.w
  let wa ← idx3 wb ci
  let badW0 ← valBad fin wa acc
  let badW ← SP.and badW0 fin
  SP.trapIf (if ck.wsum then badW else z)
  let r ← SP.callNext more selfId ipn ci (zfn.flatten ++ wfnw ++ accnw ++ [bn, pFC])
  SP.mux more r one

def wSrc (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
  SP.regionC rid "binpcs_wsum" 1 (5 * fd.wv + 12) (wProg rid fd la ck)

/-- The Frobenius region's program: the tables `sT` and `tT` of the coin `alpha`, checked against the
advice tables. -/
def frobProg (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let pFC ← SP.arg0
  let alpha ← streamExt one fd.alpha
  let oneE ← SP.extConst 1
  let mut pows : List Nat := [oneE, alpha]
  for _ in List.range 62 do
    let x ← SP.extMul (pows.getD (pows.length - 1) 0) alpha
    pows := pows ++ [x]
  let a64 ← SP.extLinC 0 [(pows.getD 32 0, 1, 1)]
  let a128 ← SP.extLinC 0 [(pows.getD 32 0, 2, 1)]
  let a192 ← SP.extMul a128 a64
  let a256 ← SP.extLinC 0 [(pows.getD 32 0, 3, 1)]
  let (sTab, tTab) ← frobTabs pows [oneE, a64, a128, a192, a256]
  let sb ← addC pFC la.sTab
  let mut bads : List Nat := []
  for a in List.range 64 do
    let c ← addC sb (3 * a)
    let bb ← valBad one c (sTab.getD a 0)
    bads := bads ++ [bb]
  let tb ← addC pFC la.tTab
  for j in List.range 12 do
    let c ← addC tb (3 * j)
    let bb ← valBad one c (tTab.getD (j % 5) 0)
    bads := bads ++ [bb]
  let bad ← orAll bads
  SP.trapIf (if ck.frob then bad else z)
  return one

def frobSrc (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
  SP.regionC rid "binpcs_frob" 1 0 (frobProg fd la ck)

/-- The sigma region's program: a lane transposes one limb of the comb table into rows and folds them
by `alpha`, the last checking the sum against the advice `sigma` cell. -/
def sigProg (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let l ← SP.arg0
  let accw ← (List.range 5).mapM fun k => SP.carryIn k
  let pFC ← SP.carryIn 5
  let alpha ← streamExt one fd.alpha
  let cb ← addC pFC (la.comb + 192 * (fd.K - 1))
  let lh ← SP.shr l 1
  let base ← SP.add cb lh
  let ws ← (List.range 64).mapM fun u => do
    let c ← addC base (3 * u)
    let (x, y) ← SP.consRead one c
    SP.mux l y x
  let rows ← transpose64 ws
  let mut h ← SP.extFromWords [rows.getD 63 0, z, z, z, z]
  for bb in (List.range 63).reverse do
    let m ← SP.extMul h alpha
    let rb ← SP.extFromWords [rows.getD bb 0, z, z, z, z]
    h ← SP.extAdd m rb
  let acc ← SP.extFromWords accw
  let a64 ← SP.extLinC 0 [(alpha, 6, 1)]
  let m ← SP.extMul acc a64
  let accn ← SP.extAdd m h
  let more ← SP.neZero l
  let fin ← SP.not more
  let sc ← addC pFC la.sig
  let bad0 ← valBad fin sc accn
  let bad ← SP.and bad0 fin
  SP.trapIf (if ck.sig then bad else z)
  let ln ← SP.subK l 1#64
  let accnw ← SP.extToWords accn
  let r ← SP.callNext more selfId ln z (accnw ++ [pFC])
  SP.mux more r one

def sigSrc (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
  SP.regionC rid "binpcs_sigma" 1 6 (sigProg rid fd la ck)

/-- The final evaluation region's program: a lane adds one block's term of the final polynomial
folded by the tail coins, the last checking the sum against the advice final evaluation cell. -/
def feProg (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let bt ← SP.arg0
  let nb ← SP.arg1
  let accw ← (List.range 5).mapM fun k => SP.carryIn k
  let pFC ← SP.carryIn 5
  let m := fd.fm
  let rt ← (List.range fd.fv).mapM fun t => streamExt one (fd.rp (fd.tf + t))
  let s1 ← SP.shl bt (m + 2).toUInt8
  let s2 ← SP.shl bt m.toUInt8
  let s5 ← SP.add s1 s2
  let wa ← addC s5 fd.finPos
  let par := if m > 0 then some (fd.finPos % 2) else none
  let fw ← arenaWordsDyn one wa (5 * 2 ^ m) par
  let mut cur ← (List.range (2 ^ m)).mapM fun c => SP.extFromWords ((fw.drop (5 * c)).take 5)
  for t in List.range m do
    let mut nxt : List Nat := []
    for j in List.range (cur.length / 2) do
      let pr ← SP.extMul (rt.getD t 0) (cur.getD (2 * j + 1) 0)
      let x ← SP.extAdd (cur.getD (2 * j) 0) pr
      nxt := nxt ++ [x]
    cur := nxt
  let mut term := cur.headD 0
  for t in (List.range fd.fv).drop m do
    let bf ← bitE bt (t - m)
    let op ← SP.extLin 1 [(rt.getD t 0, 0)]
    let pr ← SP.extMul bf op
    let sel ← SP.extLin 1 [(pr, 0)]
    term ← SP.extMul term sel
  let acc ← SP.extFromWords accw
  let accn ← SP.extAdd acc term
  let b1 ← SP.addK bt 1#64
  let more ← SP.ltu b1 nb
  let fin ← SP.not more
  let fc ← addC pFC la.fe
  let bad0 ← valBad fin fc accn
  let bad ← SP.and bad0 fin
  SP.trapIf (if ck.fe then bad else z)
  let accnw ← SP.extToWords accn
  let r ← SP.callNext more selfId b1 nb (accnw ++ [pFC])
  SP.mux more r one

def feSrc (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
  SP.regionC rid "binpcs_final_eval" 1 6 (feProg rid fd la ck)

/-- The sum-check end region's program: the rounds replayed from the advice `sigma`, checked against
the advice final evaluation times the advice `W`. -/
def finProg (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let pFC ← SP.arg0
  let sc ← addC pFC la.sig
  let sig ← readVal one sc
  let mut c := sig
  for i in List.range fd.wv do
    let c0 ← streamExt one (fd.sc.getD i 0)
    let c2 ← streamExt one (fd.sc.getD i 0 + 5)
    let a ← streamExt one (fd.rp i)
    let c2a ← SP.extMul c2 a
    let s ← SP.extLin 0 [(c, 0), (c2, 0), (c2a, 0)]
    let sa ← SP.extMul s a
    if i < fd.tf then
      let b ← streamExt one (fd.bs.getD i 0)
      let e0 ← streamExt one (fd.terms.getD i 0)
      let e1 ← streamExt one (fd.terms.getD i 0 + 5)
      let e1a ← SP.extMul e1 a
      let e ← SP.extAdd e0 e1a
      let be ← SP.extMul b e
      c ← SP.extLin 0 [(c0, 0), (sa, 0), (be, 0)]
    else
      c ← SP.extAdd c0 sa
  let fc ← addC pFC la.fe
  let fe ← readVal one fc
  let ws ← (List.range fd.K).mapM fun i => do
    let wc ← addC pFC (la.w + 3 * i)
    readVal one wc
  let wsum ← SP.extLin 0 (ws.map fun x => (x, 0))
  let rhs ← SP.extMul fe wsum
  let diff ← SP.extAdd c rhs
  let badS ← extNonZero diff
  SP.trapIf (if ck.sumcheck then badS else z)
  return one

def finSrc (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
  SP.regionC rid "binpcs_sumcheck_end" 1 0 (finProg fd la ck)

/-! ## 5. The statement (`dw`-word root, no zero padding), entries, and `vpBook` -/

def paramsDomain : UInt8 := 0x2D
def stmtDomain : UInt8 := 0x2E

/-- Canonical LE bytes of `descriptorWordsEnc r enc` (`BinPcsParams::descriptor_words`). -/
def paramsBytes (r : Row) (enc : OpeningEncoding) : Bytes :=
  (descriptorWordsEnc r enc).flatMap le64

/-- Deterministic 32-byte (4-word) `BinPcsParams` digest (`TurboSHAKE256` domain `0x2D`),
baked as compile-time constants into `vpBook`'s `stmtWords` so `verify_recursive_opening_step`
cryptographically rejects any `vpBook` compiled for mismatched `BinPcsParams`. -/
def paramsDigest (r : Row) (enc : OpeningEncoding) : Bytes :=
  Dsig.Emit.turboShake256List (paramsBytes r enc) paramsDomain 32

/-- The 4 little-endian 64-bit words of `paramsDigest r enc`. -/
def paramsDigestWords (r : Row) (enc : OpeningEncoding) : List (BitVec 64) :=
  (Dsig.Spine.BinPcsVerify.chunks 8 (paramsDigest r enc)).map fun c =>
    BitVec.ofNat 64 (Dsig.Spine.BinPcsVerify.leNat c)

/-- The bytes the statement digest hashes: 32-byte `paramsDigest`, `pre` (empty for `.fresh`,
200-byte aligned `DuplexState` for `.bound`), the `8 dw`-byte `root` (no zero padding), and
each claim's `(z, v)` bytes. -/
def stmtBytes (paramsDig pre root : Bytes) (claims : List (List Dsig.Spine.BinPcsVerify.E × Dsig.Spine.BinPcsVerify.E)) :
    Bytes :=
  paramsDig ++ pre ++ root ++
    claims.flatMap fun cl => Dsig.Spine.BinPcsVerify.extsBytes cl.1 ++ Dsig.Spine.BinPcsVerify.extBytes cl.2

/-- The 32-byte statement digest exposed as the VM's `settled_root`, binding `(r, enc)`. -/
def stmtDigest (r : Row) (enc : OpeningEncoding) (pre root : Bytes)
    (claims : List (List Dsig.Spine.BinPcsVerify.E × Dsig.Spine.BinPcsVerify.E)) :
    Bytes :=
  Dsig.Emit.turboShake256List (stmtBytes (paramsDigest r enc) pre root claims) stmtDomain 32

/-- The statement digest's four words, computed from compile-time `pws = paramsDigestWords r enc`,
`sp` (empty for `.fresh`, 25 words for `.bound`), the `dw`-word root at `rootPos`, and the claims at
`fd.points`/`fd.values`. -/
def stmtWords (pws : List (BitVec 64)) (fd : FdShape) (dw rootPos : Nat) (sp : List Nat) : SP (List Nat) := do
  let one ← SP.const 1#64
  let pConsts ← pws.mapM SP.const
  let root ← streamDigest dw one rootPos
  let mut m := pConsts ++ sp ++ root
  for i in List.range fd.K do
    let pw ← arenaWordsAt one (fd.points.getD i 0) (5 * fd.bitVars)
    let vw ← arenaWordsAt one (fd.values.getD i 0) 5
    m := m ++ pw ++ vw
  let st ← spongeState m stmtDomain
  return st.take 4

/-- Run the field half (final codeword + 6 field regions) from base region id `rb`. -/
def runFieldHalf (rb : Nat) (fs : FcShape) (fd : FdShape) (pFC qOn : Nat) : SP Unit := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let ids ← (List.range 8).mapM fun k => SP.const (BitVec.ofNat 64 (rb + k))
  let nA ← SP.const (BitVec.ofNat 64 (2 ^ (fs.cb + fs.lb)))
  let nB ← SP.const (BitVec.ofNat 64 (2 ^ (fs.cb + fs.la)))
  let _ ← SP.callC qOn (ids.getD 0 0) z nA [pFC]
  let _ ← SP.callC qOn (ids.getD 1 0) z nB [pFC]
  let kc ← SP.const (BitVec.ofNat 64 fd.K)
  let pP0 ← SP.const (BitVec.ofNat 64 (fd.points.headD 0))
  let pL0 ← SP.const (BitVec.ofNat 64 (fd.lanes.headD 0))
  let _ ← SP.callC one (ids.getD 2 0) z kc [pP0, pL0, one, z, z, z, z, pFC]
  let _ ← SP.callC one (ids.getD 4 0) pFC z []
  let four ← SP.const 4#64
  let _ ← SP.callC one (ids.getD 5 0) four z [z, z, z, z, z, pFC]
  let nfe ← SP.const (BitVec.ofNat 64 (2 ^ (fd.fv - fd.fm)))
  let _ ← SP.callC one (ids.getD 6 0) z nfe [z, z, z, z, z, pFC]
  let _ ← SP.callC one (ids.getD 7 0) pFC z []

/-- Query-phase entry for `OpeningEncoding.merged`, the opening's regions numbered from `o`
(`vpBook`): stage `s`'s leaf and climb at `o + 3 + 2 s` and `o + 4 + 2 s`, the field half after
them. -/
def qpEntryMerged (pws : List (BitVec 64)) (ar : TxArena) (sts : List QpStage) (fs : FcShape) (fd : FdShape) (powBits : Nat)
    (ck : QpChecks) (o : Nat) (sp : List Nat) (kk : Nat) (_r : Nat) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let hdr := qpHdr ar
  let dc ← SP.const (BitVec.ofNat 64 (stmtCell ar sts.length))
  let dw ← readCells one dc 2
  let sw ← stmtWords pws fd (sts.headD default).dw (sts.headD default).rootPos sp
  let badD ← neqWords dw sw
  let nc ← SP.const (BitVec.ofNat 64 (hdr + 4 * sts.length))
  let (_, pFC) ← SP.consRead one nc
  let qOn ← SP.const (if ck.query then 1#64 else 0#64)
  runFieldHalf (o + 3 + 2 * sts.length) fs fd pFC qOn
  let mut kPrev := kk
  let mut pPrev ← SP.const (BitVec.ofNat 64 ar.sCell)
  let mut pFprev := z
  let mut bads : List Nat := []
  for (st, s) in sts.zipIdx do
    let hc ← SP.const (BitVec.ofNat 64 (hdr + 4 * s))
    let hw ← readCells one hc 4
    let nbase := hw.getD 0 z
    let next := hw.getD 1 z
    let nsib := hw.getD 2 z
    let pSib := hw.getD 3 z
    let pSym := hw.getD 4 z
    let pQ := hw.getD 5 z
    let pL := hw.getD 6 z
    let pF := hw.getD 7 z
    let leafId ← SP.const (BitVec.ofNat 64 (o + 3 + 2 * s))
    let climbId ← SP.const (BitVec.ofNat 64 (o + 4 + 2 * s))
    let mut kS := kk
    let pFo := if s + 1 = sts.length then pFC else pF
    if s = 0 then
      let want ← SP.shl kk st.k.toUInt8
      let b1 ← neqWords [nbase, next] [want, z]
      bads := bads ++ [b1]
      let _ ← SP.callC qOn leafId z kk [pSym, pQ, pFo]
    else
      let b1 ← neqWords [nbase] [z]
      bads := bads ++ [b1]
      kS ← SP.callC qOn leafId z kPrev [z, z, pPrev, pFprev, pL, pSym, pQ, next, pFo]
    let half0 ← SP.const (BitVec.ofNat 64 (2 ^ (st.h - 1)))
    let _ ← SP.callC qOn climbId z kS [z, pQ, pSib, nsib, one, half0]
    kPrev := kS
    if s > 0 then pPrev := pL
    pFprev := pF
  let mut badNonce : List Nat := []
  if powBits = 0 && ck.nonce then
    let nw ← arenaWordsAt one fd.noncePos 1
    let b ← neqWords nw [z]
    badNonce := [b]
  let bad ← orAll ((if ck.count ∧ ck.query then bads else []) ++ badNonce ++ [badD])
  SP.trapIf bad
  return dc

/-- Per-stage region assignment for `OpeningEncoding.canopyPaths`. -/
structure CanopyStageIds where
  leafId : Nat
  canopyId : Option Nat
  pathId : Option Nat
  deriving Repr

def assignCanopyIds (o : Nat) (sts : List QpStage) : List CanopyStageIds × Nat := Id.run do
  let mut nextId : Nat := o + 2
  let mut out : Array CanopyStageIds := #[]
  for st in sts do
    let lid := nextId; nextId := nextId + 1
    let cid := if st.canopy > 0 then some nextId else none
    if st.canopy > 0 then nextId := nextId + 1
    let pid := if st.h > st.canopy then some nextId else none
    if st.h > st.canopy then nextId := nextId + 1
    out := out.push ⟨lid, cid, pid⟩
  return (out.toList, nextId)

/-- Query-phase entry for `OpeningEncoding.canopyPaths`.
Per stage `s`, the 4 header cells at `hdr + 4 * s` hold:
`(nbase, next), (nsib, pSib), (pSym, pCan), (ncan, pF)`. -/
def qpEntryCanopy (pws : List (BitVec 64)) (ar : TxArena) (sts : List QpStage) (cids : List CanopyStageIds) (rb : Nat)
    (fs : FcShape) (fd : FdShape) (nq powBits : Nat) (ck : QpChecks)
    (sp : List Nat) (_kk : Nat) (_r : Nat) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let hdr := qpHdr ar
  let dc ← SP.const (BitVec.ofNat 64 (stmtCell ar sts.length))
  let dw ← readCells one dc 2
  let sw ← stmtWords pws fd (sts.headD default).dw (sts.headD default).rootPos sp
  let badD ← neqWords dw sw
  let nc ← SP.const (BitVec.ofNat 64 (hdr + 4 * sts.length))
  let (_, pFC) ← SP.consRead one nc
  let qOn ← SP.const (if ck.query then 1#64 else 0#64)
  runFieldHalf rb fs fd pFC qOn
  let nqC ← SP.const (BitVec.ofNat 64 nq)
  let mut pFprev := z
  let mut badCnt : List Nat := []
  let mut badCan0 : List Nat := []
  for ((st, cid), s) in (sts.zip cids).zipIdx do
    let hc ← SP.const (BitVec.ofNat 64 (hdr + 4 * s))
    let hw ← readCells one hc 4
    let nbase := hw.getD 0 z
    let next := hw.getD 1 z
    let nsib := hw.getD 2 z
    let pSib := hw.getD 3 z
    let pSym := hw.getD 4 z
    let pCan := hw.getD 5 z
    let ncan := hw.getD 6 z
    let pF := hw.getD 7 z
    let pathLen := st.h - st.canopy
    let wantBase ← SP.const (BitVec.ofNat 64 (if s = 0 then nq * 2 ^ st.k else 0))
    let wantExt ← SP.const (BitVec.ofNat 64 (if s = 0 then 0 else nq * (2 ^ st.k - 1)))
    let wantSib ← SP.const (BitVec.ofNat 64 (nq * pathLen))
    let wantCan ← SP.const (BitVec.ofNat 64 (2 ^ st.canopy))
    let b1 ← neqWords [nbase, next, nsib, ncan] [wantBase, wantExt, wantSib, wantCan]
    badCnt := badCnt ++ [b1]
    -- Verify canopy tree up to root
    match cid.canopyId with
    | some cidN =>
      let cidC ← SP.const (BitVec.ofNat 64 cidN)
      let lim ← SP.const (BitVec.ofNat 64 (2 ^ st.canopy))
      let hC ← SP.const (BitVec.ofNat 64 st.h)
      let _ ← SP.callC qOn cidC one lim [pCan, hC, one]
    | none =>
      -- `c = 0`: the single canopy digest sits at heap slot 1 (`pCan + 3`) and must equal `root`
      let can1 ← addC pCan 3
      let d ← readCells qOn can1 (dCells st.dw)
      let root ← streamDigest st.dw qOn st.rootPos
      let b0 ← neqWords d root
      let b0q ← SP.and b0 qOn
      if ck.canopy then badCan0 := badCan0 ++ [b0q]
    -- Verify all `nq` queries' leaves, paths, and folds
    let lidC ← SP.const (BitVec.ofNat 64 cid.leafId)
    let pFo := if s + 1 = sts.length then pFC else pF
    if s = 0 then
      let _ ← SP.callC qOn lidC z nqC [pSym, pSib, pCan, pFo]
    else
      let extWord0 ← SP.shl pSym 1
      let _ ← SP.callC qOn lidC z nqC [extWord0, pSib, pCan, pFprev, pFo]
    pFprev := pF
  let mut badNonce : List Nat := []
  if powBits = 0 && ck.nonce then
    let nw ← arenaWordsAt one fd.noncePos 1
    let b ← neqWords nw [z]
    badNonce := [b]
  let bad ← orAll ((if ck.count ∧ ck.query then badCnt else []) ++ badCan0 ++ badNonce ++ [badD])
  SP.trapIf bad
  return dc

/-- The verifier program `vpBook` for row `r` and plan `p` (supports both `.merged` and
`.canopyPaths`, and both `.fresh` and `.bound`), its regions numbered from `o`: the entry `o`, the
transcript chain `o + 1`, then the query list, stage and field regions. A book that runs the
opening after regions of its own (`TransparentEmit.book`) builds it at the base where they end;
the standalone book has `o = 0`. -/
def vpBook (name : String) (r : Row) (p : TxPlan) (ck : QpChecks := {}) (o : Nat := 0) : SemBook :=
  let pws := paramsDigestWords r p.encoding
  let sts := qpStages r p
  let tws := Dsig.Spine.BinPcsVerify.twBases r.shape.d0 (r.shape.wordVars + 1)
  let n := sts.length
  let fs := fcShape r p
  let fd := fdShape r p
  let la : AdvLay := ⟨2 ^ (fs.fv + fs.lir), fd.K⟩
  let spOpt := if p.isBound then some (spCell p.arena n) else none
  let fieldRegions (rb : Nat) : List SemSrc :=
    [fcaSrc rb tws fs la ck, fcbSrc (rb + 1) tws fs la ck, colsSrc (rb + 2) (rb + 3) fd la ck,
      wSrc (rb + 3) fd la ck, frobSrc (rb + 4) fd la ck, sigSrc (rb + 5) fd la ck, feSrc (rb + 6) fd la ck,
      finSrc (rb + 7) fd la ck]
  match p.encoding with
  | .merged =>
    let rb := o + 3 + 2 * n
    { name, hashKind := .turboShake12, rootMode := .arenaHashPtr,
      srcs := [txEntrySrc p.lanes.length p.arena p.nq .merged spOpt
            (qpEntryMerged pws p.arena sts fs fd r.powBits ck o) o,
          txSrc p.lanes.length p.bits p.powBits p.table {} o, qSrc p.arena p.nq o] ++
        ((sts.zipIdx).flatMap fun (st, s) =>
          [if s = 0 then leaf0Src p.arena tws st (n = 1) ck o else leafSrc (o + 3 + 2 * s) s tws st (s + 1 = n) ck,
            climbSrc (o + 4 + 2 * s) s st ck]) ++
        fieldRegions rb }
  | .canopyPaths =>
    let (cids, rb) := assignCanopyIds o sts
    let stageRegions := ((sts.zip cids).zipIdx).flatMap fun ((st, cid), s) =>
      let leaf := if s = 0 then
          canopyLeaf0Src cid.leafId cid.pathId p.arena tws st (n = 1) ck
        else
          canopyLeafSrc cid.leafId s cid.pathId p.arena tws st (s + 1 = n) ck
      let can := match cid.canopyId with | some id => [canopySrc id s st ck] | none => []
      let path := match cid.pathId with | some id => [canopyPathSrc id s st ck] | none => []
      [leaf] ++ can ++ path
    { name, hashKind := .turboShake12, rootMode := .arenaHashPtr,
      srcs := [txEntrySrc p.lanes.length p.arena p.nq .canopyPaths spOpt
            (qpEntryCanopy pws p.arena sts cids rb fs fd p.nq r.powBits ck) o,
          txSrc p.lanes.length p.bits p.powBits p.table {} o] ++
        stageRegions ++ fieldRegions rb }

/-! ## 6. Queue climb (`OpeningEncoding.merged`) is `BinPcsVerify.rootFromOpening` -/

abbrev Item := Nat × Bytes

section SuiteModel

variable (ms : MerkleSuite)

/-- One addressed climb lane: updates `(lvl, half)` when `p = n / 2 < half`, then merges with
partner or climbs with the next sibling at `(tree, curLvl, p - curHalf)`. -/
def qstep (tree lvl half : Nat) : List Item → List Bytes → Option (List Item × Item × List Bytes × Nat × Nat)
  | [], _ => none
  | [(n, d)], sibs =>
    let p := n / 2
    let (curLvl, curHalf) := if p < half then (lvl + 1, half / 2) else (lvl, half)
    (climbOne ms tree curLvl curHalf n d sibs).map fun (x, s) => ([], x, s, curLvl, curHalf)
  | (n, d) :: (m, e) :: rest, sibs =>
    let p := n / 2
    let (curLvl, curHalf) := if p < half then (lvl + 1, half / 2) else (lvl, half)
    if m == n ^^^ 1 then some (rest, (p, hashNode ms tree curLvl (p - curHalf) d e), sibs, curLvl, curHalf)
    else (climbOne ms tree curLvl curHalf n d sibs).map fun (x, s) => ((m, e) :: rest, x, s, curLvl, curHalf)

/-- The addressed climb chain: lanes until a node of index `1`, carrying `(lvl, half)`. -/
def qrun (tree : Nat) : Nat → Nat → Nat → List Item → List Bytes → Option (Bytes × List Bytes)
  | 0, _, _, _, _ => none
  | f + 1, lvl, half, q, sibs => match qstep ms tree lvl half q sibs with
    | none => none
    | some (rest, x, s, curLvl, curHalf) =>
      if x.1 = 1 then some (x.2, s) else qrun tree f curLvl curHalf (rest ++ [x]) s

theorem xor_one (n : Nat) : n ^^^ 1 = 2 * (n / 2) + (1 - n % 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    have : (2 * (n / 2) + (1 - n % 2)) % 2 = 1 - n % 2 := by omega
    rw [this]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  | succ i =>
    simp only [Nat.testBit_succ]
    have h1 : (1 : Nat) / 2 = 0 := rfl
    have h2 : (2 * (n / 2) + (1 - n % 2)) / 2 = n / 2 := by omega
    rw [h1, h2]; simp

/-- Every index in `[2^j, 2^(j+1))`: a level of the tree, `j` levels below the root. -/
def InLvl (j : Nat) (l : List Item) : Prop := ∀ x ∈ l, 2 ^ j ≤ x.1 ∧ x.1 < 2 ^ (j + 1)

/-- Level-tracking invariant when entering a level whose parents sit in `[2^j, 2^(j+1))` at level
`lvl`: either already at `(lvl, 2^j)` or just finishing the level below at `(lvl - 1, 2^(j+1))`. -/
def LvlReady (lvl j lvlIn halfIn : Nat) : Prop :=
  (lvlIn = lvl ∧ halfIn = 2 ^ j) ∨ (lvl = lvlIn + 1 ∧ halfIn = 2 ^ (j + 1))

theorem lvlStep_ready {lvl j lvlIn halfIn : Nat} (p : Nat)
    (hr : LvlReady lvl j lvlIn halfIn) (hp1 : 2 ^ j ≤ p) (hp2 : p < 2 ^ (j + 1)) :
    (if p < halfIn then (lvlIn + 1, halfIn / 2) else (lvlIn, halfIn)) = (lvl, 2 ^ j) := by
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hlt : ¬ p < 2 ^ j := by omega
    simp [hlt]
  · simp only [hp2, ↓reduceIte, Prod.mk.injEq, true_and]
    omega

theorem qrun_mono (tree : Nat) : ∀ (f g lvl half : Nat) (q : List Item) (s : List Bytes) (r : Bytes × List Bytes),
    qrun ms tree f lvl half q s = some r → qrun ms tree (f + g) lvl half q s = some r
  | 0, _, _, _, _, _, _, h => by simp [qrun] at h
  | f + 1, g, lvl, half, q, s, r, h => by
    rw [show f + 1 + g = (f + g) + 1 by omega]
    simp only [qrun] at h ⊢
    split at h
    · exact absurd h (by simp)
    · rename_i rest x s' curLvl curHalf _
      split at h
      · simp [*] at h ⊢
      · simp only [*, ↓reduceIte]; exact qrun_mono tree f g curLvl curHalf _ _ _ h

theorem climbOne_fst {tree lvl half n : Nat} {d : Bytes} {sibs : List Bytes} {x : Item} {s : List Bytes}
    (h : climbOne ms tree lvl half n d sibs = some (x, s)) : x.1 = n / 2 := by
  cases sibs with
  | nil => simp [climbOne] at h
  | cons t ts =>
    simp only [climbOne, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; rfl

/-- **A level's addressed climb lanes equal `climb tree lvl (2^j)`.** -/
theorem qrun_climb (tree lvl j : Nat) (hj : 1 ≤ j) : ∀ (L R : List Item) (sibs : List Bytes) (L' : List Item)
    (s : List Bytes) (f lvlIn halfIn : Nat), InLvl (j + 1) L → InLvl j R → L ≠ [] →
    LvlReady lvl j lvlIn halfIn → climb ms tree lvl (2 ^ j) L sibs = some (L', s) →
    qrun ms tree (f + L'.length) lvlIn halfIn (L ++ R) sibs = qrun ms tree f lvl (2 ^ j) (R ++ L') s
  | [], _, _, _, _, _, _, _, _, _, hne, _, _ => absurd rfl hne
  | [(n, d)], R, sibs, L', s, f, lvlIn, halfIn, hL, hR, _, hr, h => by
    simp only [climb, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, s1⟩, hc, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    have hn := hL (n, d) (by simp)
    have hx := climbOne_fst ms hc
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have h2 : 2 ≤ 2 ^ j := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj; simpa using this
    have hstep := lvlStep_ready (n / 2) hr (by simp only at hn; omega) (by simp only at hn; omega)
    have hx1 : x.1 ≠ 1 := by simp only at hn; omega
    cases R with
    | nil => simp [qrun, qstep, hstep, hc, hx1]
    | cons y R =>
      have hy := hR y (by simp)
      have hne : (y.1 == n ^^^ 1) = false := by
        simp only at hn; rw [xor_one]; simp only [beq_eq_false_iff_ne, ne_eq]; omega
      obtain ⟨m, e⟩ := y
      simp only at hne
      simp [qrun, qstep, hstep, hne, hc, hx1]
  | (n, d) :: (m, e) :: rest, R, sibs, L', s, f, lvlIn, halfIn, hL, hR, _, hr, h => by
    have hn := hL (n, d) (by simp)
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have h2 : 2 ≤ 2 ^ j := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj; simpa using this
    simp only at hn
    have hstep := lvlStep_ready (n / 2) hr (by omega) (by omega)
    have hLr : InLvl (j + 1) rest := fun x hx => hL x (by simp [hx])
    have hLt : InLvl (j + 1) ((m, e) :: rest) := fun x hx => hL x (by simp_all)
    simp only [climb] at h
    by_cases hm : (m == n ^^^ 1) = true
    · simp only [hm, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨⟨l, s1⟩, hc, he⟩ := h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have hR' : InLvl j (R ++ [(n / 2, hashNode ms tree lvl (n / 2 - 2 ^ j) d e)]) := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hR x hx
        · simp only; omega
      have hx1 : n / 2 ≠ 1 := by omega
      rw [show f + ((n / 2, hashNode ms tree lvl (n / 2 - 2 ^ j) d e) :: l).length = (f + l.length) + 1 by simp; omega]
      simp only [List.cons_append, qrun, qstep, hstep, hm, ↓reduceIte, hx1]
      cases rest with
      | nil =>
        simp only [climb, Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        simp
      | cons a rest' =>
        have ih := qrun_climb tree lvl j hj (a :: rest') (R ++ [(n / 2, hashNode ms tree lvl (n / 2 - 2 ^ j) d e)])
          sibs l s1 f lvl (2 ^ j) hLr hR' (by simp) (Or.inl ⟨rfl, rfl⟩) hc
        rw [List.append_assoc, ih]; simp
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      cases hc1 : climbOne ms tree lvl (2 ^ j) n d sibs with
      | none => simp [hc1] at h
      | some p =>
        obtain ⟨x, s1⟩ := p
        rw [hc1] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨l, s2⟩, hc, he⟩ := h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        have hx := climbOne_fst ms hc1
        have hR' : InLvl j (R ++ [x]) := by
          intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hR y hy
          · rw [hx]; omega
        have ih := qrun_climb tree lvl j hj ((m, e) :: rest) (R ++ [x]) s1 l s2 f lvl (2 ^ j)
          hLt hR' (by simp) (Or.inl ⟨rfl, rfl⟩) hc
        have hx1 : x.1 ≠ 1 := by omega
        have hm' : (m == n ^^^ 1) = false := by simpa using hm
        rw [show f + (x :: l).length = (f + l.length) + 1 by simp; omega]
        simp only [List.cons_append, qrun, qstep, hstep, hm', Bool.false_eq_true, ↓reduceIte, hc1,
          Option.map_some, hx1]
        have hq : (m, e) :: (rest ++ R ++ [x]) = ((m, e) :: rest) ++ (R ++ [x]) := by simp
        rw [hq, ih]; simp

/-- A level `climb` refuses (missing sibling) is refused by `qrun`. -/
theorem qrun_climb_none (tree lvl j : Nat) (hj : 1 ≤ j) : ∀ (L R : List Item) (sibs : List Bytes)
    (f lvlIn halfIn : Nat), InLvl (j + 1) L → InLvl j R → LvlReady lvl j lvlIn halfIn →
    climb ms tree lvl (2 ^ j) L sibs = none → qrun ms tree f lvlIn halfIn (L ++ R) sibs = none
  | [], _, _, _, _, _, _, _, _, h => by simp [climb] at h
  | [(n, d)], R, sibs, f, lvlIn, halfIn, hL, hR, hr, h => by
    simp only [climb, Option.map_eq_none_iff] at h
    have hn := hL (n, d) (by simp)
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have h2 : 2 ≤ 2 ^ j := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj; simpa using this
    have hstep := lvlStep_ready (n / 2) hr (by simp only at hn; omega) (by simp only at hn; omega)
    cases f with
    | zero => simp [qrun]
    | succ f =>
      cases R with
      | nil => simp [qrun, qstep, hstep, h]
      | cons y R =>
        have hy := hR y (by simp)
        have hne : (y.1 == n ^^^ 1) = false := by
          simp only at hn; rw [xor_one]; simp only [beq_eq_false_iff_ne, ne_eq]; omega
        obtain ⟨m, e⟩ := y
        simp only at hne
        simp [qrun, qstep, hstep, hne, h]
  | (n, d) :: (m, e) :: rest, R, sibs, f, lvlIn, halfIn, hL, hR, hr, h => by
    have hn := hL (n, d) (by simp)
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have h2 : 2 ≤ 2 ^ j := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj; simpa using this
    simp only at hn
    have hstep := lvlStep_ready (n / 2) hr (by omega) (by omega)
    have hLr : InLvl (j + 1) rest := fun x hx => hL x (by simp [hx])
    have hLt : InLvl (j + 1) ((m, e) :: rest) := fun x hx => hL x (by simp_all)
    cases f with
    | zero => simp [qrun]
    | succ f =>
    simp only [climb] at h
    by_cases hm : (m == n ^^^ 1) = true
    · simp only [hm, ↓reduceIte, Option.map_eq_none_iff] at h
      have hR' : InLvl j (R ++ [(n / 2, hashNode ms tree lvl (n / 2 - 2 ^ j) d e)]) := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hR x hx
        · simp only; omega
      have hx1 : n / 2 ≠ 1 := by omega
      simp only [List.cons_append, qrun, qstep, hstep, hm, ↓reduceIte, hx1]
      rw [List.append_assoc]
      exact qrun_climb_none tree lvl j hj rest _ sibs f lvl (2 ^ j) hLr hR' (Or.inl ⟨rfl, rfl⟩) h
    · have hm' : (m == n ^^^ 1) = false := by simpa using hm
      simp only [hm', Bool.false_eq_true, ↓reduceIte] at h
      cases hc1 : climbOne ms tree lvl (2 ^ j) n d sibs with
      | none => simp [List.cons_append, qrun, qstep, hstep, hm', hc1]
      | some p =>
        obtain ⟨x, s1⟩ := p
        rw [hc1] at h
        simp only [Option.map_eq_none_iff] at h
        have hx := climbOne_fst ms hc1
        have hR' : InLvl j (R ++ [x]) := by
          intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hR y hy
          · rw [hx]; omega
        have hx1 : x.1 ≠ 1 := by omega
        simp only [List.cons_append, qrun, qstep, hstep, hm', Bool.false_eq_true, ↓reduceIte, hc1,
          Option.map_some, hx1]
        have hq : (m, e) :: (rest ++ R ++ [x]) = ((m, e) :: rest) ++ (R ++ [x]) := by simp
        rw [hq]
        exact qrun_climb_none tree lvl j hj ((m, e) :: rest) (R ++ [x]) s1 f lvl (2 ^ j) hLt hR' (Or.inl ⟨rfl, rfl⟩) h

theorem increasing_cons (a : Nat) (l : List Nat) :
    increasing (a :: l) = true ↔ (∀ b, l.head? = some b → a < b) ∧ increasing l = true := by
  cases l with
  | nil => simp [increasing]
  | cons b l => simp [increasing]

theorem climb_shape (tree lvl j : Nat) (hj : 1 ≤ j) : ∀ (L : List Item) (sibs : List Bytes) (L' : List Item)
    (s : List Bytes), InLvl (j + 1) L → increasing (L.map (·.1)) = true → climb ms tree lvl (2 ^ j) L sibs = some (L', s) →
    InLvl j L' ∧ increasing (L'.map (·.1)) = true ∧ L'.head?.map (·.1) = L.head?.map (·.1 / 2)
  | [], sibs, L', s, _, _, h => by
    simp only [climb, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [InLvl, increasing]
  | [(n, d)], sibs, L', s, hL, _, h => by
    simp only [climb, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, s1⟩, hc, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    have hn := hL (n, d) (by simp)
    have hx := climbOne_fst ms hc
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    refine ⟨fun y hy => ?_, by simp [increasing], by simp [hx]⟩
    simp only [List.mem_singleton] at hy; subst hy; simp only at hn; rw [hx]; omega
  | (n, d) :: (m, e) :: rest, sibs, L', s, hL, hinc, h => by
    have hn := hL (n, d) (by simp)
    have hmm := hL (m, e) (by simp)
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    simp only at hn hmm
    have hLr : InLvl (j + 1) rest := fun x hx => hL x (by simp [hx])
    have hLt : InLvl (j + 1) ((m, e) :: rest) := fun x hx => hL x (by simp_all)
    rw [List.map_cons, List.map_cons, increasing_cons] at hinc
    obtain ⟨hnm, hinc2⟩ := hinc
    have hnm' := hnm m rfl
    obtain ⟨hmr, hincr⟩ := (increasing_cons m _).mp hinc2
    simp only [climb] at h
    by_cases hm : (m == n ^^^ 1) = true
    · simp only [hm, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨⟨l, s1⟩, hc, he⟩ := h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      obtain ⟨ih1, ih2, ih3⟩ := climb_shape tree lvl j hj rest sibs l s1 hLr hincr hc
      have hx : m = 2 * (n / 2) + (1 - n % 2) := by rw [← xor_one]; simpa using hm
      refine ⟨fun y hy => ?_, ?_, by simp⟩
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · simp only; omega
        · exact ih1 y hy
      · simp only [List.map_cons, increasing_cons]
        refine ⟨fun b hb => ?_, ih2⟩
        rw [List.head?_map, ih3] at hb
        cases hr : rest with
        | nil => simp [hr] at hb
        | cons p rest' =>
          rw [hr] at hb hmr
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hb
          have := hmr p.1 (by simp)
          omega
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      cases hc1 : climbOne ms tree lvl (2 ^ j) n d sibs with
      | none => simp [hc1] at h
      | some p =>
        obtain ⟨x, s1⟩ := p
        rw [hc1] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨l, s2⟩, hc, he⟩ := h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        have hx := climbOne_fst ms hc1
        obtain ⟨ih1, ih2, ih3⟩ := climb_shape tree lvl j hj ((m, e) :: rest) s1 l s2 hLt
          (by simp only [List.map_cons]; exact hinc2) hc
        have hne : m ≠ 2 * (n / 2) + (1 - n % 2) := by rw [← xor_one]; simpa using hm
        refine ⟨fun y hy => ?_, ?_, by simp [hx]⟩
        · simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · rw [hx]; omega
          · exact ih1 y hy
        · simp only [List.map_cons, increasing_cons]
          refine ⟨fun b hb => ?_, ih2⟩
          rw [List.head?_map, ih3] at hb
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hb
          rw [hx]; omega

theorem qrun_iff_climbAll (tree : Nat) : ∀ (j : Nat), 1 ≤ j → ∀ (lvl lvlIn halfIn : Nat)
    (L : List Item) (sibs : List Bytes) (root : Bytes),
    InLvl j L → L ≠ [] → increasing (L.map (·.1)) = true → LvlReady lvl (j - 1) lvlIn halfIn →
    ((∃ f, qrun ms tree f lvlIn halfIn L sibs = some (root, [])) ↔
      ∃ L', climbAll ms tree j lvl L sibs = some (L', []) ∧ (L'.headD (0, [])).2 = root)
  | 0, hj, _, _, _, _, _, _, _, _, _, _ => absurd hj (by decide)
  | 1, _, lvl, lvlIn, halfIn, L, sibs, root, hL, hne, hinc, hr => by
    obtain ⟨a, rest, rfl⟩ : ∃ a rest, L = a :: rest := by
      cases L with
      | nil => exact absurd rfl hne
      | cons a rest => exact ⟨a, rest, rfl⟩
    obtain ⟨n, d⟩ := a
    have hn := hL (n, d) (by simp)
    simp only [Nat.pow_one, show 2 ^ (1 + 1) = 4 from rfl] at hn
    have h1 : n / 2 = 1 := by omega
    have hstep := lvlStep_ready (n / 2) hr (by simp [h1]) (by simp [h1])
    rw [h1] at hstep
    cases rest with
    | nil =>
      simp only [climbAll, climb, Nat.pow_zero]
      cases hc : climbOne ms tree lvl 1 n d sibs with
      | none =>
        simp only [Option.map_none]
        constructor
        · rintro ⟨f, hf⟩
          cases f with
          | zero => simp [qrun] at hf
          | succ f => simp [qrun, qstep, h1, hstep, hc] at hf
        · rintro ⟨L', hL', _⟩; simp at hL'
      | some p =>
        obtain ⟨x, s⟩ := p
        have hx := climbOne_fst ms hc
        simp only [Option.map_some]
        constructor
        · rintro ⟨f, hf⟩
          cases f with
          | zero => simp [qrun] at hf
          | succ f =>
            simp only [qrun, qstep, h1, hstep, hc, Option.map_some, hx, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hf
            obtain ⟨rfl, rfl⟩ := hf
            exact ⟨[x], rfl, rfl⟩
        · rintro ⟨L', hL', hr'⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hL'
          obtain ⟨rfl, rfl⟩ := hL'
          exact ⟨1, by simp [qrun, qstep, h1, hstep, hc, hx, ← hr']⟩
    | cons b rest =>
      obtain ⟨m, e⟩ := b
      have hmm := hL (m, e) (by simp)
      simp only [Nat.pow_one, show 2 ^ (1 + 1) = 4 from rfl] at hmm
      rw [List.map_cons, List.map_cons, increasing_cons] at hinc
      obtain ⟨hnm, hinc2⟩ := hinc
      have hnm' := hnm m rfl
      obtain ⟨hmr, _⟩ := (increasing_cons m _).mp hinc2
      have hn2 : n = 2 := by omega
      have hm3 : m = 3 := by omega
      subst hn2 hm3
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons p rest' =>
          have hp := hL p (by simp)
          have := hmr p.1 (by simp)
          simp only [Nat.pow_one, show 2 ^ (1 + 1) = 4 from rfl] at hp
          omega
      subst hrest
      have hx : (3 == 2 ^^^ 1) = true := by decide
      constructor
      · rintro ⟨f, hf⟩
        cases f with
        | zero => simp [qrun] at hf
        | succ f =>
          simp only [qrun, qstep, show (2 : Nat) / 2 = 1 from rfl, hstep, hx, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          exact ⟨[(1, hashNode ms tree lvl (1 - 1) d e)], by simp [climbAll, climb], rfl⟩
      · rintro ⟨L', hL', hr'⟩
        simp only [climbAll, climb, Nat.pow_zero, hx, ↓reduceIte, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hL'
        obtain ⟨rfl, rfl⟩ := hL'
        exact ⟨1, by simp [qrun, qstep, show (2 : Nat) / 2 = 1 from rfl, hstep, ← hr']⟩
  | j + 2, _, lvl, lvlIn, halfIn, L, sibs, root, hL, hne, hinc, hr => by
    have hca : climbAll ms tree (j + 2) lvl L sibs =
        match climb ms tree lvl (2 ^ (j + 1)) L sibs with
        | some (level, sibs) => climbAll ms tree (j + 1) (lvl + 1) level sibs
        | none => none := rfl
    rw [hca]
    have hr' : LvlReady lvl (j + 1) lvlIn halfIn := hr
    cases hc : climb ms tree lvl (2 ^ (j + 1)) L sibs with
    | none =>
      simp only
      constructor
      · rintro ⟨f, hf⟩
        have := qrun_climb_none ms tree lvl (j + 1) (by omega) L [] sibs f lvlIn halfIn hL (by simp [InLvl]) hr' hc
        simp at this; rw [this] at hf; exact absurd hf (by simp)
      · rintro ⟨_, h, _⟩; exact absurd h (by simp)
    | some p =>
      obtain ⟨L', s⟩ := p
      simp only
      obtain ⟨h1, h2, h3⟩ := climb_shape ms tree lvl (j + 1) (by omega) L sibs L' s hL hinc hc
      have hne' : L' ≠ [] := by
        intro h0; rw [h0] at h3
        cases L with
        | nil => exact hne rfl
        | cons a l => simp at h3
      have hrun := fun f => qrun_climb ms tree lvl (j + 1) (by omega) L [] sibs L' s f lvlIn halfIn hL
        (by simp [InLvl]) hne hr' hc
      simp only [List.append_nil, List.nil_append] at hrun
      have hrNext : LvlReady (lvl + 1) j lvl (2 ^ (j + 1)) := Or.inr ⟨rfl, rfl⟩
      rw [← qrun_iff_climbAll tree (j + 1) (by omega) (lvl + 1) lvl (2 ^ (j + 1)) L' s root h1 hne' h2 hrNext]
      constructor
      · rintro ⟨f, hf⟩
        exact ⟨f, by rw [← hrun]; exact qrun_mono ms tree f _ _ _ _ _ _ hf⟩
      · rintro ⟨f, hf⟩
        exact ⟨f + L'.length, by rw [hrun]; exact hf⟩

theorem increasing_map_add (c : Nat) : ∀ (l : List Nat), increasing l = true → increasing (l.map (c + ·)) = true
  | [], _ => by simp [increasing]
  | [_], _ => by simp [increasing]
  | a :: b :: l, h => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, increasing, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by simpa using increasing_map_add c (b :: l) h.2⟩

/-- **The addressed merged climb chain accepts exactly `BinPcsVerify.rootFromOpening`.** -/
theorem qrun_iff_rootFromOpening (tree h : Nat) (h0 : 0 < h) (h64 : h < 64) (leaves : List Item)
    (sibs : List Bytes) (root : Bytes) (hne : leaves ≠ []) (hinc : increasing (leaves.map (·.1)) = true)
    (hlt : ∀ x ∈ leaves, x.1 < 2 ^ h) :
    (∃ f, qrun ms tree f 1 (2 ^ (h - 1)) (leaves.map fun (i, d) => (2 ^ h + i, d)) sibs = some (root, [])) ↔
      rootFromOpening ms tree h leaves sibs = some root := by
  have hlast : ((leaves.getLast?.map (·.1)).getD 0) >>> h = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    cases hl : leaves.getLast? with
    | none => simp
    | some x =>
      have := hlt x (List.mem_of_getLast? hl)
      simp only [Option.map_some, Option.getD_some]
      exact Nat.div_eq_of_lt this
  have hL : InLvl h (leaves.map fun (i, d) => (2 ^ h + i, d)) := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨⟨i, d⟩, hi, rfl⟩ := hx
    have := hlt (i, d) hi
    simp only [Nat.pow_succ]; omega
  have hne' : (leaves.map fun (i, d) => (2 ^ h + i, d)) ≠ [] := by simpa using hne
  have hinc' : increasing ((leaves.map fun (i, d) => (2 ^ h + i, d)).map (·.1)) = true := by
    have : (leaves.map fun (i, d) => (2 ^ h + i, d)).map (·.1) = (leaves.map (·.1)).map (2 ^ h + ·) := by
      simp only [List.map_map]; rfl
    rw [this]; exact increasing_map_add _ _ hinc
  rw [qrun_iff_climbAll ms tree h h0 1 1 (2 ^ (h - 1)) _ sibs root hL hne' hinc' (Or.inl ⟨rfl, rfl⟩)]
  have hemp : leaves.isEmpty = false := by simpa using hne
  simp only [rootFromOpening, hemp, hinc, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    show h ≠ 0 by omega, show ¬ 64 ≤ h by omega, hlast, ne_eq, not_true_eq_false, or_self]
  constructor
  · rintro ⟨L', hc, hr⟩; rw [hc]; cases L' <;> simp_all
  · intro hc
    split at hc
    · rename_i level hl; exact ⟨level, hl, by simpa using hc⟩
    · exact absurd hc (by simp)

theorem qrun_satisfiable (tree : Nat) (d s : Bytes) :
    qrun ms tree 1 1 (2 ^ 0) ([(0, d)].map fun (i, d) => (2 ^ 1 + i, d)) [s] = some (hashNode ms tree 1 0 d s, []) ∧
      rootFromOpening ms tree 1 [(0, d)] [s] = some (hashNode ms tree 1 0 d s) := by
  constructor
  · simp [qrun, qstep, climbOne]
  · simp [rootFromOpening, increasing, climbAll, climb, climbOne]

theorem tooth_qrun_needs_increasing (tree : Nat) (d e s : Bytes) :
    qrun ms tree 1 1 (2 ^ 0) ([(0, d), (0, e)].map fun (i, d) => (2 ^ 1 + i, d)) [s] = some (hashNode ms tree 1 0 d s, []) ∧
      rootFromOpening ms tree 1 [(0, d), (0, e)] [s] = none := by
  constructor
  · simp [qrun, qstep, climbOne]
  · simp [rootFromOpening, increasing]

/-! ## 6b. Canopy heap + path lanes (`OpeningEncoding.canopyPaths`) are `BinPcsPaths.rootFromPaths` -/

/-- The heap equations `canopySrc` enforces on nodes `1 .. 2^c - 1`, with canopy digests at
`2^c .. 2^(c+1) - 1` and commitment root at node `1`. -/
def CanopyHeapOk (tree h c : Nat) (canopy : List Bytes) (root : Bytes) (heap : Nat → Bytes) : Prop :=
  (∀ i < 2 ^ c, heap (2 ^ c + i) = canopy.getD i []) ∧
  (∀ d < c, ∀ idx < 2 ^ d,
    heap (2 ^ d + idx) = hashNode ms tree (h - d) idx (heap (2 * (2 ^ d + idx))) (heap (2 * (2 ^ d + idx) + 1))) ∧
  heap 1 = root

theorem canopy_slice_split {α : Type} (l : List α) (idx k : Nat) :
    (l.drop (idx * 2 ^ (k + 1))).take (2 ^ (k + 1)) =
      (l.drop ((2 * idx) * 2 ^ k)).take (2 ^ k) ++
        (l.drop ((2 * idx + 1) * 2 ^ k)).take (2 ^ k) := by
  have h1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  have h2 : idx * 2 ^ (k + 1) = (2 * idx) * 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm idx 2]
  have h3 : (2 * idx) * 2 ^ k + 2 ^ k = (2 * idx + 1) * 2 ^ k := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h2, h1, List.take_add, List.drop_drop, h3]

theorem mul_two_pow_succ_eq (idx k : Nat) :
    (2 * idx + 1) * 2 ^ k + 2 ^ k = (idx + 1) * 2 ^ (k + 1) := by
  rw [Nat.pow_succ, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul, Nat.mul_comm (2 ^ k) 2,
      ← Nat.mul_assoc, Nat.mul_comm idx 2, Nat.add_assoc]
  omega

theorem mul_two_pow_left_le (idx k : Nat) :
    2 * idx * 2 ^ k + 2 ^ k ≤ (idx + 1) * 2 ^ (k + 1) :=
  calc 2 * idx * 2 ^ k + 2 ^ k
      ≤ (2 * idx * 2 ^ k + 2 ^ k) + 2 ^ k := Nat.le_add_right _ _
    _ = (2 * idx + 1) * 2 ^ k + 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]
    _ = (idx + 1) * 2 ^ (k + 1) := mul_two_pow_succ_eq idx k

theorem heap_eq_canopyRootAt (tree h c : Nat) (hc : c ≤ h) (canopy : List Bytes)
    (hlen : canopy.length = 2 ^ c) (heap : Nat → Bytes)
    (hLeaf : ∀ i < 2 ^ c, heap (2 ^ c + i) = canopy.getD i [])
    (hNode : ∀ d < c, ∀ idx < 2 ^ d,
      heap (2 ^ d + idx) = hashNode ms tree (h - d) idx (heap (2 * (2 ^ d + idx))) (heap (2 * (2 ^ d + idx) + 1))) :
    ∀ k ≤ c, ∀ idx < 2 ^ (c - k),
      heap (2 ^ (c - k) + idx) =
        canopyRootAt ms tree (h - c) idx k ((canopy.drop (idx * 2 ^ k)).take (2 ^ k)) := by
  intro k
  induction k with
  | zero =>
    intro _ idx hidx
    simp only [Nat.sub_zero, Nat.pow_zero, Nat.mul_one, canopyRootAt] at hidx ⊢
    rw [hLeaf idx hidx]
    have hlt : idx < canopy.length := by omega
    cases hd : canopy.drop idx with
    | nil =>
      have := congrArg List.length hd
      simp at this; omega
    | cons a as =>
      have hget : canopy[idx] = a := by
        have hdrop : (canopy.drop idx)[0]'(by rw [hd]; simp) = canopy[idx + 0]'(by omega) :=
          List.getElem_drop
        simpa [hd] using hdrop.symm
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, hget]
  | succ k ih =>
    intro hk idx hidx
    have hdlt : c - (k + 1) < c := by omega
    have hsub : c - k = (c - (k + 1)) + 1 := by omega
    have hpow : 2 ^ (c - k) = 2 * 2 ^ (c - (k + 1)) := by rw [hsub, Nat.pow_succ]; omega
    have hl := ih (by omega) (2 * idx) (by omega)
    have hr := ih (by omega) (2 * idx + 1) (by omega)
    have hmul : (idx + 1) * 2 ^ (k + 1) ≤ canopy.length := by
      rw [hlen]
      have h1 : idx + 1 ≤ 2 ^ (c - (k + 1)) := by omega
      calc (idx + 1) * 2 ^ (k + 1)
          ≤ 2 ^ (c - (k + 1)) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ ((c - (k + 1)) + (k + 1)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ c := by rw [Nat.sub_add_cancel hk]
    rw [canopy_slice_split canopy idx k]
    have hlenA : ((canopy.drop (2 * idx * 2 ^ k)).take (2 ^ k)).length = 2 ^ k := by
      rw [List.length_take, List.length_drop]
      have := mul_two_pow_left_le idx k
      omega
    have hlenB : ((canopy.drop ((2 * idx + 1) * 2 ^ k)).take (2 ^ k)).length = 2 ^ k := by
      rw [List.length_take, List.length_drop]
      have := mul_two_pow_succ_eq idx k
      omega
    rw [Dsig.Spine.BinPcsPaths.canopyRootAt_append tree k (h - c) idx _ _ hlenA hlenB]
    rw [hNode (c - (k + 1)) hdlt idx hidx]
    have hch1 : 2 * (2 ^ (c - (k + 1)) + idx) = 2 ^ (c - k) + 2 * idx := by omega
    have hlvl : h - (c - (k + 1)) = h - c + k + 1 := by omega
    rw [hch1, Nat.add_assoc (2 ^ (c - k)) (2 * idx) 1, hlvl, hl, hr]

/-- **The canopy heap + path climber accepts exactly `Dsig.Spine.BinPcsPaths.rootFromPaths`.** -/
theorem canopy_iff_rootFromPaths (tree h c : Nat) (hc : c ≤ h) (canopy : List Bytes)
    (hlen : canopy.length = 2 ^ c) (queries : List (Nat × Bytes × List Bytes)) (root : Bytes) :
    (∃ heap, CanopyHeapOk ms tree h c canopy root heap ∧
      queries.all (fun q => q.1 < 2 ^ h && q.2.2.length == h - c &&
        heap (2 ^ c + (q.1 >>> (h - c))) == climbPath ms tree 0 q.1 q.2.1 q.2.2) = true) ↔
      rootFromPaths ms tree h c canopy queries = some root := by
  constructor
  · rintro ⟨heap, ⟨hLeaf, hNode, hRoot⟩, hQ⟩
    have hTop := heap_eq_canopyRootAt ms tree h c hc canopy hlen heap hLeaf hNode c (Nat.le_refl c) 0 (by simp)
    simp only [Nat.sub_self, Nat.pow_zero, Nat.add_zero, Nat.zero_mul, List.drop_zero] at hTop
    rw [← hlen, List.take_length] at hTop
    have hCanRoot : canopyRoot ms tree (h - c) c canopy = root := by
      unfold canopyRoot; rw [← hTop, hRoot]
    have hAll : queries.all (queryOk ms tree h c canopy) = true := by
      rw [List.all_eq_true] at hQ ⊢
      intro q hq
      have hq' := hQ q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq'
      obtain ⟨⟨h1, h2⟩, h3⟩ := hq'
      have hshift : q.1 >>> (h - c) < 2 ^ c := by
        rw [Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ h = 2 ^ (h - c) * 2 ^ c := by
          rw [Nat.mul_comm, ← Nat.pow_add, Nat.add_sub_of_le hc]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact h1)
      have hget : canopy[q.1 >>> (h - c)]? = some (heap (2 ^ c + (q.1 >>> (h - c)))) := by
        rw [hLeaf _ hshift, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      simp only [queryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hget, Option.some.injEq]
      exact ⟨⟨h1, h2⟩, h3⟩
    simp [rootFromPaths, hc, hlen, hAll, hCanRoot]
  · intro hrf
    simp only [rootFromPaths, hc, hlen, true_and] at hrf
    split at hrf
    · rename_i hAll
      simp only [Option.some.injEq] at hrf
      let heap : Nat → Bytes := fun node =>
        if node = 0 then []
        else if node < 2 ^ c then
          let d := Nat.log2 node
          let idx := node - 2 ^ d
          canopyRootAt ms tree (h - c) idx (c - d) ((canopy.drop (idx * 2 ^ (c - d))).take (2 ^ (c - d)))
        else canopy.getD (node - 2 ^ c) []
      have hLeaf : ∀ i < 2 ^ c, heap (2 ^ c + i) = canopy.getD i [] := by
        intro i hi
        have hge : ¬ 2 ^ c + i < 2 ^ c := by omega
        simp [heap, hge]
      have hlog : ∀ d idx, idx < 2 ^ d → Nat.log2 (2 ^ d + idx) = d := by
        intro d idx hidx
        have h1 : 2 ^ d ≤ 2 ^ d + idx := by omega
        have h2 : 2 ^ d + idx < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        have hge := (Nat.le_log2 (by have := Nat.two_pow_pos d; omega)).mpr h1
        have hlt : Nat.log2 (2 ^ d + idx) < d + 1 := Classical.byContradiction fun hcon => by
          have : d + 1 ≤ Nat.log2 (2 ^ d + idx) := by omega
          have := (Nat.le_log2 (by have := Nat.two_pow_pos d; omega)).mp this
          omega
        omega
      have hNode : ∀ d < c, ∀ idx < 2 ^ d,
          heap (2 ^ d + idx) = hashNode ms tree (h - d) idx (heap (2 * (2 ^ d + idx))) (heap (2 * (2 ^ d + idx) + 1)) := by
        intro d hd idx hidx
        have hpow_lt : 2 ^ d + idx < 2 ^ c := by
          have : 2 ^ (d + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at this; omega
        have hne0 : 2 ^ d + idx ≠ 0 := by have := Nat.two_pow_pos d; omega
        have hld : Nat.log2 (2 ^ d + idx) = d := hlog d idx hidx
        have hsub : c - d = (c - (d + 1)) + 1 := by omega
        have hmul : (idx + 1) * 2 ^ (c - d) ≤ canopy.length := by
          rw [hlen]
          calc (idx + 1) * 2 ^ (c - d)
              ≤ 2 ^ d * 2 ^ (c - d) := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (d + (c - d)) := (Nat.pow_add 2 _ _).symm
            _ = 2 ^ c := by rw [Nat.add_sub_of_le (by omega)]
        have hEvalChild : ∀ (b : Nat) (hb : b < 2),
            heap (2 * (2 ^ d + idx) + b) =
              canopyRootAt ms tree (h - c) (2 * idx + b) (c - (d + 1))
                ((canopy.drop ((2 * idx + b) * 2 ^ (c - (d + 1)))).take (2 ^ (c - (d + 1)))) := by
          intro b hb
          have hch : 2 * (2 ^ d + idx) + b = 2 ^ (d + 1) + (2 * idx + b) := by rw [Nat.pow_succ]; omega
          have hidx' : 2 * idx + b < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
          rw [hch]
          by_cases hdc : d + 1 = c
          · subst hdc
            rw [hLeaf (2 * idx + b) hidx']
            simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, canopyRootAt]
            have hlt : 2 * idx + b < canopy.length := by omega
            cases hdrop : canopy.drop (2 * idx + b) with
            | nil => have := congrArg List.length hdrop; simp at this; omega
            | cons x xs =>
              have hget : canopy[2 * idx + b] = x := by
                have hd0 : (canopy.drop (2 * idx + b))[0]'(by rw [hdrop]; simp) = canopy[(2 * idx + b) + 0]'(by omega) :=
                  List.getElem_drop
                simpa [hdrop] using hd0.symm
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, hget]
          · have hltc : 2 ^ (d + 1) + (2 * idx + b) < 2 ^ c := by
              have : 2 ^ (d + 2) ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.pow_succ] at this; omega
            have hld' := hlog (d + 1) (2 * idx + b) hidx'
            simp [heap, hltc, hld']
        have hLch := hEvalChild 0 (by decide)
        have hRch := hEvalChild 1 (by decide)
        simp only [Nat.add_zero] at hLch
        rw [hLch, hRch]
        simp only [heap, hne0, hpow_lt, ↓reduceIte, hld, Nat.add_sub_cancel_left]
        have hmul' : (idx + 1) * 2 ^ (c - (d + 1) + 1) ≤ canopy.length := by rw [← hsub]; exact hmul
        rw [hsub, canopy_slice_split canopy idx (c - (d + 1))]
        have hlenA : ((canopy.drop (2 * idx * 2 ^ (c - (d + 1)))).take (2 ^ (c - (d + 1)))).length = 2 ^ (c - (d + 1)) := by
          rw [List.length_take, List.length_drop]
          have := mul_two_pow_left_le idx (c - (d + 1))
          omega
        have hlenB : ((canopy.drop ((2 * idx + 1) * 2 ^ (c - (d + 1)))).take (2 ^ (c - (d + 1)))).length = 2 ^ (c - (d + 1)) := by
          rw [List.length_take, List.length_drop]
          have := mul_two_pow_succ_eq idx (c - (d + 1))
          omega
        rw [Dsig.Spine.BinPcsPaths.canopyRootAt_append tree (c - (d + 1)) (h - c) idx _ _ hlenA hlenB]
        have hlvl : h - c + (c - (d + 1)) + 1 = h - d := by omega
        rw [hlvl]
      have hRoot : heap 1 = root := by
        cases hc0 : c with
        | zero =>
          subst hc0
          have h1 := hLeaf 0 (by simp)
          simp only [Nat.pow_zero, Nat.add_zero] at h1
          rw [h1, ← hrf]
          simp only [canopyRoot, canopyRootAt]
          cases canopy with
          | nil => simp at hlen
          | cons a as => simp
        | succ c' =>
          have hlt1 : 1 < 2 ^ c := by
            rw [hc0]; have := Nat.two_pow_pos c'; rw [Nat.pow_succ]; omega
          simp only [heap, show (1 : Nat) ≠ 0 by decide, hlt1, ↓reduceIte,
            show Nat.log2 1 = 0 by decide, Nat.pow_zero, Nat.sub_self, Nat.sub_zero, Nat.zero_mul,
            List.drop_zero]
          rw [← hlen, List.take_length, ← hrf]; rfl
      refine ⟨heap, ⟨hLeaf, hNode, hRoot⟩, ?_⟩
      rw [List.all_eq_true] at hAll ⊢
      intro q hq
      have hq' := hAll q hq
      simp only [queryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq'
      obtain ⟨⟨h1, h2⟩, h3⟩ := hq'
      have hshift : q.1 >>> (h - c) < 2 ^ c := by
        rw [Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ h = 2 ^ (h - c) * 2 ^ c := by
          rw [Nat.mul_comm, ← Nat.pow_add, Nat.add_sub_of_le hc]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact h1)
      have hget : canopy[q.1 >>> (h - c)]? = some (heap (2 ^ c + (q.1 >>> (h - c)))) := by
        rw [hLeaf _ hshift, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      rw [hget, Option.some.injEq] at h3
      simp [h1, h2, h3]
    · exact absurd hrf (by simp)

/-- Satisfiable: height 2, canopy depth 1, one leaf at index 0. -/
theorem canopy_satisfiable (tree : Nat) (d s c1 : Bytes) :
    let c0 := hashNode ms tree 1 0 d s
    let root := hashNode ms tree 2 0 c0 c1
    rootFromPaths ms tree 2 1 [c0, c1] [(0, d, [s])] = some root := by
  simp [rootFromPaths, queryOk, climbPath, canopyRoot, canopyRootAt, pairUp]

/-- Tooth: changing a sibling causes `rootFromPaths` to refuse when the digest differs. -/
theorem tooth_canopy_refuses_bad_sibling (tree : Nat) (d s s' c1 : Bytes)
    (hne : hashNode ms tree 1 0 d s ≠ hashNode ms tree 1 0 d s') :
    let c0 := hashNode ms tree 1 0 d s
    rootFromPaths ms tree 2 1 [c0, c1] [(0, d, [s'])] = none := by
  simp [rootFromPaths, queryOk, climbPath, hne]

#assert_std_axioms qrun_iff_rootFromOpening qrun_satisfiable tooth_qrun_needs_increasing
#assert_std_axioms canopy_iff_rootFromPaths canopy_satisfiable tooth_canopy_refuses_bad_sibling

/-! ## 7. What the program checks is `BinPcsVerify.verify` -/

open Dsig.Spine.BinPcsVerify (verify claimsBad shapeBad colsOk sumcheckOk coins queryPhase Proof
  Transcript totalFolds E) in
theorem verify_ok_iff (r : Row) (root : Bytes) (claims : List (List E × E)) (pf : Proof)
    (t : Transcript) :
    verify ms r root claims pf t = .ok () ↔
      claimsBad r claims = false ∧ shapeBad r claims pf = false ∧ colsOk claims pf = true ∧
      sumcheckOk r claims pf (coins ms r root claims pf t) = true ∧
      ¬(r.powBits = 0 ∧ pf.nonce ≠ 0) ∧
      (coins ms r root claims pf t).powWord % 2 ^ r.powBits = 0 ∧
      pf.canopies.isEmpty = true ∧
      queryPhase ms r root pf ((coins ms r root claims pf t).rs.take (totalFolds r)) pf.final
        (coins ms r root claims pf t).qIdx = .ok () := by
  unfold verify Dsig.Spine.BinPcsVerify.verifyAt
  by_cases h1 : claimsBad r claims <;> simp only [h1] <;> try simp
  by_cases h2 : shapeBad r claims pf <;> simp only [h2] <;> try simp
  by_cases h3 : colsOk claims pf <;> simp only [h3] <;> try simp
  by_cases h4 : sumcheckOk r claims pf (coins ms r root claims pf t) <;> simp [h4]
  by_cases h5 : r.powBits = 0 ∧ pf.nonce ≠ 0
  · simp [h5]
  · have h5' : r.powBits = 0 → pf.nonce = 0 := fun h =>
      Classical.byContradiction fun hn => h5 ⟨h, hn⟩
    simp only [h5, ↓reduceIte]
    by_cases h6 : (coins ms r root claims pf t).powWord % 2 ^ r.powBits = 0
    · simp only [h6, ↓reduceIte, true_and]
      by_cases h7 : pf.canopies = []
      · simp only [h7, ↓reduceIte, true_and]
        exact ⟨fun h => ⟨h5', h⟩, fun h => h.2⟩
      · simp [h7]
    · simp [h6]

#assert_std_axioms verify_ok_iff

end SuiteModel

/-! ## 7b. In-Circuit Child Sumcheck & `CarriedMatrixClaim` RLC Folding Book (`recursiveClaimFoldBook`)

Verifies `K` deferred child step proofs' `BinExt` sumcheck polynomial rounds (`degree = 2` and
`degree = 3` in both monomial and domain-node Lagrange forms), `0x30` `TurboSHAKE12` word-duplex
Fiat–Shamir transcript replay, and `CarriedMatrixClaim` random-linear-combination (`RLC`) folding
across `G` public-matrix groups **100% in-circuit** inside `sem_vm`, settling a 32-byte digest
binding every child statement and every single folded root `(matrix_id, kind, r*, v*)` claim. -/

/-- `5 * x = 4 * x + x` without `IntMul`. -/
def mul5SP (x : Nat) : SP Nat := do
  let x4 ← SP.shl x 2
  SP.add x4 x

/-- `6 * x = 4 * x + 2 * x` without `IntMul`. -/
def mul6SP (x : Nat) : SP Nat := do
  let x4 ← SP.shl x 2
  let x2 ← SP.shl x 1
  SP.add x4 x2

/-- `9 * x = 8 * x + x` without `IntMul`. -/
def mul9SP (x : Nat) : SP Nat := do
  let x8 ← SP.shl x 3
  SP.add x8 x

/-- Allocate a 5-word `GF(2^320)` element into immutable arena cells (`hashAlloc` + `consAlloc`). -/
def packExt5 (en : Nat) (ws : List Nat) : SP Nat := do
  let hp ← SP.hashAlloc en (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0) (ws.getD 3 0)
  SP.consAlloc en hp (ws.getD 4 0)

/-- Read a 5-word `GF(2^320)` element packed by `packExt5`. -/
def unpackExt5 (en cPtr : Nat) : SP (List Nat) := do
  let (hp, w4) ← SP.consRead en cPtr
  let (w0, w1, w2, w3) ← SP.hashRead en hp
  return [w0, w1, w2, w3, w4]

/-- Mask set when `e` (`GF(2^320)` wire) is nonzero. -/
def extNonZeroMask (e : Nat) : SP Nat := do
  let ws ← SP.extToWords e
  let o ← orAll ws
  SP.neZero o

/-- Region 1 (`rec_fold_duplex_row`, `ncarry = 30`): replays `nDuplex` blocks of the `0x30`
unframed `TurboSHAKE12` word duplex (`BinTranscript`), carrying `st[0..24]`, absorbed word cursor
`aCur`, squeezed block cursor `oCur`, and base pointers `(pDuplex, pAbsorbed, pSqueezed)`. -/
def recFoldDuplexRowSrc : SemSrc := SP.regionC 1 "rec_fold_duplex_row" 1 30 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let two ← SP.const 2#64
  let seventeen ← SP.const 17#64
  let dom30 ← SP.const 0x30#64
  let hi80 ← SP.const 0x8000000000000000#64
  let fmtW ← SP.const (BitVec.ofNat 64 Dsig.Spine.BinPcsVerify.Transcript.formatWord)
  let selfId ← SP.const 1#64
  let idx ← SP.arg0
  let nDuplex ← SP.arg1
  let st ← (List.range 25).mapM SP.carryIn
  let aCur ← SP.carryIn 25
  let oCur ← SP.carryIn 26
  let pDuplex ← SP.carryIn 27
  let pAbsorbed ← SP.carryIn 28
  let pSqueezed ← SP.carryIn 29

  let dOff ← SP.shl idx 1
  let dCell ← SP.add pDuplex dOff
  let dw ← readCells one dCell 2
  let resetFlag := dw.getD 0 z
  let blkLen := dw.getD 1 z
  let isSqueeze := dw.getD 2 z
  let padZero := dw.getD 3 z

  let okRst ← SP.ltu resetFlag two
  let okSq ← SP.ltu isSqueeze two
  let okLen ← SP.ltu blkLen seventeen
  let isIdx0 ← SP.isZero idx
  let rstMask ← SP.bit0 resetFlag
  let notRst ← SP.isZero resetFlag
  let badIdx0 ← SP.and isIdx0 notRst
  let badPad0 ← SP.neZero padZero

  let baseSt ← st.mapM fun w => SP.mux rstMask z w
  let wa ← SP.add pAbsorbed aCur
  let msg ← arenaWordsDyn one wa 16

  -- On transcript reset, block must absorb `FORMAT_WORD` (`"dsig/w1\0"`) as word 0.
  let hasWord0 ← SP.ltu z blkLen
  let badRstEmpty ← SP.and rstMask (← SP.isZero hasWord0)
  let badFmt ← SP.and rstMask (← neqWords [msg.getD 0 z] [fmtW])

  let mut permIn : List Nat := []
  for i in List.range 25 do
    if i < 16 then
      let ic ← SP.const (BitVec.ofNat 64 i)
      let inRange ← SP.ltu ic blkLen
      let mw ← SP.and inRange (msg.getD i z)
      let atPad ← SP.isZero (← SP.xor ic blkLen)
      let pw ← SP.and atPad dom30
      let x ← SP.xor mw pw
      let pi ← SP.xor (baseSt.getD i z) x
      permIn := permIn ++ [pi]
    else if i = 16 then
      let c16 ← SP.const 16#64
      let atPad16 ← SP.isZero (← SP.xor c16 blkLen)
      let pw16 ← SP.and atPad16 dom30
      let x16 ← SP.xor pw16 hi80
      let pi16 ← SP.xor (baseSt.getD 16 z) x16
      permIn := permIn ++ [pi16]
    else
      permIn := permIn ++ [baseSt.getD i z]

  let out ← SP.perm permIn

  let sqMask ← SP.bit0 isSqueeze
  let oOff ← mul9SP oCur
  let oCell ← SP.add pSqueezed oOff
  let sqWords ← readCells sqMask oCell 9
  let badSq ← SP.and sqMask (← neqWords sqWords ((out.take 17) ++ [z]))

  let badShape ← orAll [← SP.isZero okRst, ← SP.isZero okSq, ← SP.isZero okLen,
    badIdx0, badPad0, badRstEmpty, badFmt, badSq]
  SP.trapIf badShape

  let nextACur ← SP.add aCur blkLen
  let nextOCur ← SP.add oCur isSqueeze
  let idx1 ← SP.addK idx 1#64
  let more ← SP.ltu idx1 nDuplex
  let r ← SP.callNext more selfId idx1 nDuplex (out ++ [nextACur, nextOCur, pDuplex, pAbsorbed, pSqueezed])
  SP.mux more r nextOCur

/-- Region 2 (`rec_fold_child_row`, `ncarry = 6`): binds `nChildren` child statements and optional
`vpBook` opening `settled_root`s against the authenticated duplex stream `pAbsorbed` and folds
them into a 32-byte `TurboSHAKE12` chain digest. -/
def recFoldChildRowSrc : SemSrc := SP.regionC 2 "rec_fold_child_row" 1 6 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let two ← SP.const 2#64
  let selfId ← SP.const 2#64
  let idx ← SP.arg0
  let nChildren ← SP.arg1
  let acc ← (List.range 4).mapM SP.carryIn
  let pChildren ← SP.carryIn 4
  let pAbsorbed ← SP.carryIn 5

  let cOff ← mul5SP idx
  let cCell ← SP.add pChildren cOff
  let cw ← readCells one cCell 5
  let childDig := cw.take 4
  let vpDig := (cw.drop 4).take 4
  let aStmtOff := cw.getD 8 z
  let hasVpFlag := cw.getD 9 z

  let okFlag ← SP.ltu hasVpFlag two
  let vpMask ← SP.bit0 hasVpFlag
  let badVpLink ← SP.and vpMask (← neqWords childDig vpDig)

  let wa ← SP.add pAbsorbed aStmtOff
  let streamDig ← arenaWordsDyn one wa 4
  let badStream ← neqWords childDig streamDig

  let bad ← orAll [← SP.isZero okFlag, badVpLink, badStream]
  SP.trapIf bad

  let st ← spongeState (acc ++ childDig ++ vpDig ++ [idx, hasVpFlag]) stmtDomain
  let nextAcc := st.take 4
  let idx1 ← SP.addK idx 1#64
  let more ← SP.ltu idx1 nChildren
  let fin ← SP.isZero more
  let r ← SP.callNext more selfId idx1 nChildren (nextAcc ++ [pChildren, pAbsorbed])
  let ptr ← SP.hashAlloc fin (nextAcc.getD 0 z) (nextAcc.getD 1 z) (nextAcc.getD 2 z) (nextAcc.getD 3 z)
  SP.mux more r ptr

/-- Region 4 (`rec_fold_sumcheck_round`, `ncarry = 9`): verifies `nRounds` rounds of a `GF(2^320)`
sumcheck chain carrying the 5-word running claim across adjacent rows (`mode` 0: monomial deg-2
`[c0, c2]`, 1: domain-node Lagrange deg-2 `[p(0), p(X)]`, 2: domain-node Lagrange deg-3
`[p(0), p(X), p(X+1)]`, 3: monomial deg-3 `[c0, c2, c3]`). -/
def recFoldSumcheckRoundSrc : SemSrc := SP.regionC 4 "rec_fold_sumcheck_round" 1 9 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let four ← SP.const 4#64
  let selfId ← SP.const 4#64
  let t ← SP.arg0
  let nRounds ← SP.arg1
  let claimW ← (List.range 5).mapM SP.carryIn
  let mode ← SP.carryIn 5
  let pRounds ← SP.carryIn 6
  let pAbsorbed ← SP.carryIn 7
  let pSqueezed ← SP.carryIn 8

  let okMode ← SP.ltu mode four
  SP.trapIf (← SP.isZero okMode)

  let rCell ← SP.add pRounds t
  let (aMsgOff, oChalWordOff) ← SP.consRead one rCell
  let pSqWords ← SP.shl pSqueezed 1
  let chalWa ← SP.add pSqWords oChalWordOff
  let rW ← arenaWordsDyn one chalWa 5
  let r ← SP.extFromWords rW

  let msgWa ← SP.add pAbsorbed aMsgOff
  let msgW ← arenaWordsDyn one msgWa 15
  let m0 ← SP.extFromWords (msgW.take 5)
  let m1 ← SP.extFromWords ((msgW.drop 5).take 5)
  let m2 ← SP.extFromWords ((msgW.drop 10).take 5)
  let claim ← SP.extFromWords claimW

  -- Mode 0: `c0 + r * ((claim + c2) + r * c2)`
  let rc2 ← SP.extMul r m1
  let inner0 ← SP.extLin 0 [(claim, 0), (m1, 0), (rc2, 0)]
  let rInner0 ← SP.extMul r inner0
  let out0 ← SP.extAdd m0 rInner0

  -- Mode 1: Lagrange deg-2 over `{0, 1, X}` (`c2 = scK1 * claim + scK2 * (m1 + m0)`)
  let d10 ← SP.extAdd m1 m0
  let c2_1 ← SP.extLinC 0 [(claim, 0, scK1), (d10, 0, scK2)]
  let rp1 ← SP.extLin 1 [(r, 0)]
  let c2rp1 ← SP.extMul c2_1 rp1
  let cm1 ← SP.extAdd claim c2rp1
  let rcm1 ← SP.extMul r cm1
  let out1 ← SP.extAdd m0 rcm1

  -- Mode 2: Lagrange deg-3 over `{0, 1, X, X + 1}`
  let s3 ← SP.extLin 0 [(claim, 0), (m1, 0), (m2, 0)]
  let a3 ← SP.extLinC 0 [(s3, 0, scK2)]
  let a2 ← SP.extLinC 0 [(c2_1, 0, 1), (a3, 0, BinExt320.ofWords 3 0 0 0 0)]
  let a1 ← SP.extLin 0 [(claim, 0), (a2, 0), (a3, 0)]
  let ra3 ← SP.extMul r a3
  let t2 ← SP.extAdd a2 ra3
  let rt2 ← SP.extMul r t2
  let t1 ← SP.extAdd a1 rt2
  let rt1 ← SP.extMul r t1
  let out2 ← SP.extAdd m0 rt1

  -- Mode 3: Monomial deg-3 `c0 + r * ((claim + c2 + c3) + r * (c2 + r * c3))`
  let rm2 ← SP.extMul r m2
  let u2 ← SP.extAdd m1 rm2
  let ru2 ← SP.extMul r u2
  let u1 ← SP.extAdd s3 ru2
  let ru1 ← SP.extMul r u1
  let out3 ← SP.extAdd m0 ru1

  let w0 ← SP.extToWords out0
  let w1 ← SP.extToWords out1
  let w2 ← SP.extToWords out2
  let w3 ← SP.extToWords out3
  let isM1 ← SP.isZero (← SP.xor mode (← SP.const 1#64))
  let isM2 ← SP.isZero (← SP.xor mode (← SP.const 2#64))
  let isM3 ← SP.isZero (← SP.xor mode (← SP.const 3#64))
  let nextW ← (List.range 5).mapM fun k => do
    let a ← SP.mux isM1 (w1.getD k z) (w0.getD k z)
    let b ← SP.mux isM2 (w2.getD k z) a
    SP.mux isM3 (w3.getD k z) b

  let t1_idx ← SP.addK t 1#64
  let more ← SP.ltu t1_idx nRounds
  let fin ← SP.isZero more
  let rNext ← SP.callNext more selfId t1_idx nRounds (nextW ++ [mode, pRounds, pAbsorbed, pSqueezed])
  let packed ← packExt5 fin nextW
  SP.mux more rNext packed

/-- Region 3 (`rec_fold_sumcheck_loop`, `ncarry = 3`): verifies `nSumchecks` child sumcheck
instances and checks each reduced evaluation `reduced == finalValA * weightB + offsetC`. -/
def recFoldSumcheckLoopSrc : SemSrc := SP.regionC 3 "rec_fold_sumcheck_loop" 1 3 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let two ← SP.const 2#64
  let selfId ← SP.const 3#64
  let roundId ← SP.const 4#64
  let idx ← SP.arg0
  let nSumchecks ← SP.arg1
  let pSumchecks ← SP.carryIn 0
  let pAbsorbed ← SP.carryIn 1
  let pSqueezed ← SP.carryIn 2

  let scOff ← mul6SP idx
  let scCell ← SP.add pSumchecks scOff
  let sw ← readCells one scCell 6
  let mode := sw.getD 0 z
  let nRounds := sw.getD 1 z
  let pRounds := sw.getD 2 z
  let initClaimCell := sw.getD 3 z
  let finalValAOff := sw.getD 4 z
  let weightCell := sw.getD 5 z
  let offsetCell := sw.getD 6 z
  let zeroInitFlag := sw.getD 7 z
  let aInitOff := sw.getD 8 z
  let checkAInitFlag := sw.getD 9 z
  let pad0 := sw.getD 10 z
  let pad1 := sw.getD 11 z

  let okRounds ← SP.ltu z nRounds
  let okZ ← SP.ltu zeroInitFlag two
  let okA ← SP.ltu checkAInitFlag two
  let initW := (← readCells one initClaimCell 3).take 5
  let zMask ← SP.bit0 zeroInitFlag
  let badZeroInit ← SP.and zMask (← neqWords initW [z, z, z, z, z])
  let aMask ← SP.bit0 checkAInitFlag
  let initStreamW ← arenaWordsDyn one (← SP.add pAbsorbed aInitOff) 5
  let badAInit ← SP.and aMask (← neqWords initW initStreamW)

  let redPtr ← SP.callC one roundId z nRounds (initW ++ [mode, pRounds, pAbsorbed, pSqueezed])
  let redW ← unpackExt5 one redPtr
  let red ← SP.extFromWords redW

  let valAW ← arenaWordsDyn one (← SP.add pAbsorbed finalValAOff) 5
  let wtBW := (← readCells one weightCell 3).take 5
  let offCW := (← readCells one offsetCell 3).take 5
  let valA ← SP.extFromWords valAW
  let wtB ← SP.extFromWords wtBW
  let offC ← SP.extFromWords offCW
  let prod ← SP.extMul valA wtB
  let rhs ← SP.extAdd prod offC
  let diff ← SP.extAdd red rhs
  let badFin ← extNonZeroMask diff

  let bad ← orAll [← SP.isZero okRounds, ← SP.isZero okZ, ← SP.isZero okA,
    ← SP.neZero pad0, ← SP.neZero pad1, badZeroInit, badAInit, badFin]
  SP.trapIf bad

  let idx1 ← SP.addK idx 1#64
  let more ← SP.ltu idx1 nSumchecks
  let r ← SP.callNext more selfId idx1 nSumchecks [pSumchecks, pAbsorbed, pSqueezed]
  SP.mux more r idx1

/-- Region 7 (`rec_fold_eq_coord_row`, `ncarry = 11`): evaluates `eq(r_i, r*) = ∏_j (1 + r_i[j] + r*[j])`
across `j = 0 .. nVars - 1` while verifying `r*[j]` against either `point_0[j]` (`checkK1Flag = 1`)
or the `j`-th sumcheck challenge in `pSqueezed` (`checkK1Flag = 0`). -/
def recFoldEqCoordRowSrc : SemSrc := SP.regionC 7 "rec_fold_eq_coord_row" 1 11 do
  let one ← SP.const 1#64
  let selfId ← SP.const 7#64
  let j ← SP.arg0
  let nVars ← SP.arg1
  let prodW ← (List.range 5).mapM SP.carryIn
  let curPtOff ← SP.carryIn 5
  let curRStarWordOff ← SP.carryIn 6
  let pRounds ← SP.carryIn 7
  let checkK1Flag ← SP.carryIn 8
  let pAbsorbed ← SP.carryIn 9
  let pSqueezed ← SP.carryIn 10

  let riW ← arenaWordsDyn one (← SP.add pAbsorbed curPtOff) 5
  let rsW ← arenaWordsDyn one curRStarWordOff 5

  let k1Mask ← SP.bit0 checkK1Flag
  let multiMask ← SP.isZero checkK1Flag
  let badK1 ← SP.and k1Mask (← neqWords rsW riW)

  let rCell ← SP.add pRounds j
  let (_, oChalWordOff) ← SP.consRead multiMask rCell
  let pSqWords ← SP.shl pSqueezed 1
  let chalW ← arenaWordsDyn multiMask (← SP.add pSqWords oChalWordOff) 5
  let badChal ← SP.and multiMask (← neqWords rsW chalW)
  SP.trapIf (← SP.or badK1 badChal)

  let prod ← SP.extFromWords prodW
  let ri ← SP.extFromWords riW
  let rs ← SP.extFromWords rsW
  let eq1 ← SP.extLin 1 [(ri, 0), (rs, 0)]
  let nextProd ← SP.extMul prod eq1
  let nextProdW ← SP.extToWords nextProd

  let nextPtOff ← SP.addK curPtOff 5#64
  let nextRsOff ← SP.addK curRStarWordOff 5#64
  let j1 ← SP.addK j 1#64
  let more ← SP.ltu j1 nVars
  let fin ← SP.isZero more
  let r ← SP.callNext more selfId j1 nVars
    (nextProdW ++ [nextPtOff, nextRsOff, pRounds, checkK1Flag, pAbsorbed, pSqueezed])
  let packed ← packExt5 fin nextProdW
  SP.mux more r packed

/-- Region 6 (`rec_fold_rlc_claim_row`, `ncarry = 27`): accumulates `Σ_i α^i v_i` and
`Σ_i α^i eq(r_i, r*)` across `kClaims >= 2` claims of `nVars` variables without `IntMul`. -/
def recFoldRlcClaimRowSrc : SemSrc := SP.regionC 6 "rec_fold_rlc_claim_row" 1 27 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const 6#64
  let eqId ← SP.const 7#64
  let i ← SP.arg0
  let kClaims ← SP.arg1
  let alphaW ← (List.range 5).mapM SP.carryIn
  let alphaPowW ← (List.range 5).mapM fun k => SP.carryIn (5 + k)
  let rlcVW ← (List.range 5).mapM fun k => SP.carryIn (10 + k)
  let wAtW ← (List.range 5).mapM fun k => SP.carryIn (15 + k)
  let nVars ← SP.carryIn 20
  let curClaimOff ← SP.carryIn 21
  let pRStarCell ← SP.carryIn 22
  let pRounds ← SP.carryIn 23
  let pAbsorbed ← SP.carryIn 24
  let pSqueezed ← SP.carryIn 25
  let fiveNVars ← SP.carryIn 26

  let valOff ← SP.add curClaimOff fiveNVars
  let viW ← arenaWordsDyn one (← SP.add pAbsorbed valOff) 5
  let pRsWord0 ← SP.shl pRStarCell 1
  let eqPtr ← SP.callC one eqId z nVars
    ([one, z, z, z, z] ++ [curClaimOff, pRsWord0, pRounds, z, pAbsorbed, pSqueezed])
  let eqW ← unpackExt5 one eqPtr

  let alpha ← SP.extFromWords alphaW
  let alphaPow ← SP.extFromWords alphaPowW
  let rlcV ← SP.extFromWords rlcVW
  let wAt ← SP.extFromWords wAtW
  let vi ← SP.extFromWords viW
  let eqVal ← SP.extFromWords eqW

  let termV ← SP.extMul alphaPow vi
  let nextRlcV ← SP.extAdd rlcV termV
  let termW ← SP.extMul alphaPow eqVal
  let nextWAt ← SP.extAdd wAt termW
  let nextAlphaPow ← SP.extMul alphaPow alpha

  let nextRlcVW ← SP.extToWords nextRlcV
  let nextWAtW ← SP.extToWords nextWAt
  let nextAlphaPowW ← SP.extToWords nextAlphaPow

  let stride ← SP.addK fiveNVars 5#64
  let nextClaimOff ← SP.add curClaimOff stride
  let i1 ← SP.addK i 1#64
  let more ← SP.ltu i1 kClaims
  let fin ← SP.isZero more
  let r ← SP.callNext more selfId i1 kClaims
    (alphaW ++ nextAlphaPowW ++ nextRlcVW ++ nextWAtW ++
      [nVars, nextClaimOff, pRStarCell, pRounds, pAbsorbed, pSqueezed, fiveNVars])
  let p1 ← packExt5 fin nextRlcVW
  let p2 ← packExt5 fin nextWAtW
  let pairPtr ← SP.consAlloc fin p1 p2
  SP.mux more r pairPtr

/-- Region 8 (`rec_fold_rstar_hash_row`, `ncarry = 5`): hashes all `nVars` coordinates of `r*`
into a 4-word `TurboSHAKE12` digest so every bit of `r*` is bound into `settled_root`. -/
def recFoldRStarHashRowSrc : SemSrc := SP.regionC 8 "rec_fold_rstar_hash_row" 1 5 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const 8#64
  let j ← SP.arg0
  let nVars ← SP.arg1
  let acc ← (List.range 4).mapM SP.carryIn
  let curRsOff ← SP.carryIn 4

  let rsW ← arenaWordsDyn one curRsOff 5
  let st ← spongeState (acc ++ [j] ++ rsW) stmtDomain
  let nextAcc := st.take 4
  let nextRsOff ← SP.addK curRsOff 5#64
  let j1 ← SP.addK j 1#64
  let more ← SP.ltu j1 nVars
  let fin ← SP.isZero more
  let r ← SP.callNext more selfId j1 nVars (nextAcc ++ [nextRsOff])
  let ptr ← SP.hashAlloc fin (nextAcc.getD 0 z) (nextAcc.getD 1 z) (nextAcc.getD 2 z) (nextAcc.getD 3 z)
  SP.mux more r ptr

/-- Region 5 (`rec_fold_group_loop`, `ncarry = 7`): verifies `nGroups` `CarriedMatrixClaim` RLC
folding proofs in-circuit (`k = 1` exact 0-round path and `k >= 2` `nVars`-round degree-2 RLC
sumcheck) and commits every single folded root `(matrix_id, kind, r*, v*)` claim into `groupsAcc`. -/
def recFoldGroupLoopSrc : SemSrc := SP.regionC 5 "rec_fold_group_loop" 1 7 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let four ← SP.const 4#64
  let selfId ← SP.const 5#64
  let roundId ← SP.const 4#64
  let rlcId ← SP.const 6#64
  let eqId ← SP.const 7#64
  let rsHashId ← SP.const 8#64
  let g ← SP.arg0
  let nGroups ← SP.arg1
  let acc ← (List.range 4).mapM SP.carryIn
  let pGroups ← SP.carryIn 4
  let pAbsorbed ← SP.carryIn 5
  let pSqueezed ← SP.carryIn 6

  let gOff ← mul9SP g
  let gCell ← SP.add pGroups gOff
  let gw ← readCells one gCell 9
  let mId := gw.take 6
  let kindLen := gw.getD 6 z
  let kt0 := gw.getD 7 z
  let kt1 := gw.getD 8 z
  let kt2 := gw.getD 9 z
  let nVars := gw.getD 10 z
  let kClaims := gw.getD 11 z
  let aGroupHeadOff := gw.getD 12 z
  let oAlphaWordOff := gw.getD 13 z
  let pRounds := gw.getD 14 z
  let pRStarCell := gw.getD 15 z
  let aFoldedValOff := gw.getD 16 z
  let pad0 := gw.getD 17 z

  let okVars ← SP.ltu z nVars
  let okClaims ← SP.ltu z kClaims
  let okKlLo ← SP.ltu z kindLen
  let okKlHi ← SP.ltu kindLen four

  -- Verify `bind_fold_claims` header in authenticated duplex stream `pAbsorbed`.
  let hdrW ← arenaWordsDyn one (← SP.add pAbsorbed aGroupHeadOff) 11
  let badMid ← neqWords (hdrW.take 6) mId
  let isKl1 ← SP.isZero (← SP.xor kindLen one)
  let isKl2 ← SP.isZero (← SP.xor kindLen (← SP.const 2#64))
  let isKl3 ← SP.isZero (← SP.xor kindLen (← SP.const 3#64))
  let bKl1 ← SP.and isKl1 (← neqWords ((hdrW.drop 6).take 3) [kt0, nVars, kClaims])
  let bKl2 ← SP.and isKl2 (← neqWords ((hdrW.drop 6).take 4) [kt0, kt1, nVars, kClaims])
  let bKl3 ← SP.and isKl3 (← neqWords ((hdrW.drop 6).take 5) [kt0, kt1, kt2, nVars, kClaims])

  let aClaimsOff ← SP.add aGroupHeadOff (← SP.addK kindLen 8#64)
  let fiveNVars ← mul5SP nVars
  let pRsWord0 ← SP.shl pRStarCell 1
  let foldedValW ← arenaWordsDyn one (← SP.add pAbsorbed aFoldedValOff) 5

  let isK1 ← SP.isZero (← SP.subK kClaims 1#64)
  let isMulti ← SP.ltu one kClaims

  -- `kClaims == 1`: verify `rStar == point_0` and `foldedVal == val_0`.
  let _ ← SP.callC isK1 eqId z nVars
    ([one, z, z, z, z] ++ [aClaimsOff, pRsWord0, pRounds, one, pAbsorbed, pSqueezed])
  let val0Off ← SP.add aClaimsOff fiveNVars
  let val0W ← arenaWordsDyn isK1 (← SP.add pAbsorbed val0Off) 5
  let badK1Val ← SP.and isK1 (← neqWords foldedValW val0W)

  -- `kClaims >= 2`: compute `rlcV` & `wAt` in-circuit, run `nVars`-round deg-2 sumcheck, verify final check.
  let pSqWords ← SP.shl pSqueezed 1
  let alphaW ← arenaWordsDyn isMulti (← SP.add pSqWords oAlphaWordOff) 5
  let pairPtr ← SP.callC isMulti rlcId z kClaims
    (alphaW ++ [one, z, z, z, z] ++ [z, z, z, z, z] ++ [z, z, z, z, z] ++
      [nVars, aClaimsOff, pRStarCell, pRounds, pAbsorbed, pSqueezed, fiveNVars])
  let (pRlc, pWAt) ← SP.consRead isMulti pairPtr
  let rlcVW ← unpackExt5 isMulti pRlc
  let wAtW ← unpackExt5 isMulti pWAt
  let redPtr ← SP.callC isMulti roundId z nVars (rlcVW ++ [z, pRounds, pAbsorbed, pSqueezed])
  let redW ← unpackExt5 isMulti redPtr

  let red ← SP.extFromWords redW
  let foldedVal ← SP.extFromWords foldedValW
  let wAt ← SP.extFromWords wAtW
  let rhs ← SP.extMul foldedVal wAt
  let diff ← SP.extAdd red rhs
  let badMultiFin ← SP.and isMulti (← extNonZeroMask diff)

  let bad ← orAll [← SP.isZero okVars, ← SP.isZero okClaims, ← SP.isZero okKlLo,
    ← SP.isZero okKlHi, ← SP.neZero pad0, badMid, bKl1, bKl2, bKl3, badK1Val, badMultiFin]
  SP.trapIf bad

  let rsDigPtr ← SP.callC one rsHashId z nVars [z, z, z, z, pRsWord0]
  let (rd0, rd1, rd2, rd3) ← SP.hashRead one rsDigPtr
  let st ← spongeState
    (acc ++ mId ++ [kindLen, kt0, kt1, kt2, nVars, kClaims, rd0, rd1, rd2, rd3] ++ foldedValW)
    stmtDomain
  let nextAcc := st.take 4

  let g1 ← SP.addK g 1#64
  let more ← SP.ltu g1 nGroups
  let fin ← SP.isZero more
  let r ← SP.callNext more selfId g1 nGroups (nextAcc ++ [pGroups, pAbsorbed, pSqueezed])
  let ptr ← SP.hashAlloc fin (nextAcc.getD 0 z) (nextAcc.getD 1 z) (nextAcc.getD 2 z) (nextAcc.getD 3 z)
  SP.mux more r ptr

/-- Region 0 (`rec_fold_entry`): top-level entry of `recursiveClaimFoldBook`. -/
def recFoldEntrySrc : SemSrc := SP.region 0 "rec_fold_entry" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let id1 ← SP.const 1#64
  let id2 ← SP.const 2#64
  let id3 ← SP.const 3#64
  let id5 ← SP.const 5#64
  let rootCell ← SP.const 6#64

  let hdr ← readCells one z 5
  let nDuplex := hdr.getD 0 z
  let pDuplex := hdr.getD 1 z
  let pAbsorbed := hdr.getD 2 z
  let pSqueezed := hdr.getD 3 z
  let nSumchecks := hdr.getD 4 z
  let pSumchecks := hdr.getD 5 z
  let nGroups := hdr.getD 6 z
  let pGroups := hdr.getD 7 z
  let nChildren := hdr.getD 8 z
  let pChildren := hdr.getD 9 z

  let okD ← SP.ltu z nDuplex
  let okG ← SP.ltu z nGroups
  let okC ← SP.ltu z nChildren

  let _ ← SP.callC one id1 z nDuplex (List.replicate 25 z ++ [z, z, pDuplex, pAbsorbed, pSqueezed])
  let childAccPtr ← SP.callC one id2 z nChildren [z, z, z, z, pChildren, pAbsorbed]
  let (ca0, ca1, ca2, ca3) ← SP.hashRead one childAccPtr

  let hasSc ← SP.neZero nSumchecks
  let _ ← SP.callC hasSc id3 z nSumchecks [pSumchecks, pAbsorbed, pSqueezed]

  let groupAccPtr ← SP.callC one id5 z nGroups [z, z, z, z, pGroups, pAbsorbed, pSqueezed]
  let (ga0, ga1, ga2, ga3) ← SP.hashRead one groupAccPtr

  let st ← spongeState [nChildren, nSumchecks, nGroups, ca0, ca1, ca2, ca3, ga0, ga1, ga2, ga3] stmtDomain
  let expectedRoot := st.take 4
  let claimedRoot ← readCells one rootCell 2
  let badRoot ← neqWords claimedRoot expectedRoot
  let bad ← orAll [← SP.isZero okD, ← SP.isZero okG, ← SP.isZero okC, badRoot]
  SP.trapIf bad
  return rootCell

/-- Universal in-circuit recursive child sumcheck + `CarriedMatrixClaim` RLC folding book. -/
def recursiveClaimFoldBook : SemBook :=
  { name := "recursive_claim_fold"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [recFoldEntrySrc, recFoldDuplexRowSrc, recFoldChildRowSrc, recFoldSumcheckLoopSrc,
      recFoldSumcheckRoundSrc, recFoldGroupLoopSrc, recFoldRlcClaimRowSrc, recFoldEqCoordRowSrc,
      recFoldRStarHashRowSrc] }

/-! ## 8. Artifacts -/

/-- Encode the query phase plan:
`[qpHdr, powBits, encTag, isBound, nStages]` followed per stage by `(k, h, canopy, rootPos, dw)`, `dw`
the words of the stage's Merkle digests. -/
def encodeQpPlan (ar : TxArena) (powBits : Nat) (enc : OpeningEncoding) (isBound : Bool)
    (sts : List QpStage) : ByteArray :=
  let ba := [qpHdr ar, powBits, enc.tag, if isBound then 1 else 0, sts.length].foldl
    (fun ba x => pushU64 ba (BitVec.ofNat 64 x)) ByteArray.empty
  sts.foldl (fun ba st => [st.k, st.h, st.canopy, st.rootPos, st.dw].foldl
    (fun ba x => pushU64 ba (BitVec.ofNat 64 x)) ba) ba

/-- Every check of the field half off (for forged field-advice tooth tests). -/
def noAdvice : QpChecks :=
  { fold := false, fcw := false, fci := false, comb := false, frob := false, wsum := false, sig := false,
    fe := false, cols := false, sumcheck := false }

/-- The verifier program shapes:
* The 9 KAT shapes (`Merged`, `.fresh`);
* `c27` (`2^27`, `Merged`, `.fresh`) and `t13` (`2^27`, `Merged`, `.bound`);
* `c18_canopy` (`2^18`, `CanopyPaths`, `.fresh`, `h=11, c=8, pathLen=3`),
  `c22_canopy` (`2^22`, `CanopyPaths`, `.fresh`, 2 stages, `h=[13,11], c=[8,8], pathLen=[5,3]`),
  `t13_canopy` (`2^27`, `CanopyPaths`, `.bound`, 3 stages, `h=[18,15,12], c=[7,7,7], pathLen=[11,8,5]`). -/
def vpShapes : List (String × Nat × Dsig.ConcreteSecurity.BinPcsPlan.Target × Nat × TxStart) :=
  txShapes.map (fun (n, b, t, c) => (n, b, t, c, .fresh (lbl s!"binpcs-kat/{n}") .merged)) ++
    [("c27", 27, .classical128, 1, .fresh (lbl "binpcs-kat/c27") .merged),
     ("t13", 27, .classical128, 1, .bound .merged),
     ("c18_canopy", 18, .classical128, 1, .fresh (lbl "binpcs-kat/c18_canopy") .canopyPaths),
     ("c22_canopy", 22, .classical128, 2, .fresh (lbl "binpcs-kat/c22_canopy") .canopyPaths),
     ("t13_canopy", 27, .classical128, 1, .bound .canopyPaths)]

def emitQpArtifacts (outDir : String) (only : List String := []) : IO Unit := do
  IO.FS.createDirAll outDir
  for (name, bits, t, nc, start) in vpShapes.filter fun (n, _) => only.isEmpty || only.contains n do
    match shippedRow bits t with
    | none => throw (IO.userError s!"no row {name}")
    | some r =>
      let p := txPlan r start nc
      let sts := qpStages r p
      let book := vpBook s!"vp_{name}" r p
      IO.FS.writeBinFile s!"{outDir}/vp_{name}.sembook" (encodeSemBook book)
      IO.FS.writeBinFile s!"{outDir}/vp_{name}.qpplan" (encodeQpPlan p.arena r.powBits p.encoding p.isBound sts)
      IO.FS.writeBinFile s!"{outDir}/tx_{name}.txplan" (encodeTxPlan p)
      if name == "c13" then
        for (tag, ck) in [("noleaf", ({ leaf := false, fold := false } : QpChecks)), ("noclimb", { climb := false }),
            ("nocount", { count := false }), ("nosib", { sib := false }), ("nononce", { nonce := false }),
            ("nofcw", { fcw := false }), ("noquery", { query := false }),
            ("noquery_nofield", { query := false, cols := false, sumcheck := false }),
            ("noadvice", noAdvice)] do
          IO.FS.writeBinFile s!"{outDir}/vp_{name}_{tag}.sembook" (encodeSemBook (vpBook s!"vp_{name}_{tag}" r p ck))
      if name == "c17" then
        IO.FS.writeBinFile s!"{outDir}/vp_{name}_nocount.sembook" (encodeSemBook (vpBook s!"vp_{name}_nocount" r p { count := false }))
      if name == "offcode0" then
        IO.FS.writeBinFile s!"{outDir}/vp_{name}_nofold.sembook" (encodeSemBook (vpBook s!"vp_{name}_nofold" r p { fold := false }))
      if name == "c18_canopy" then
        for (tag, ck) in [("noleaf", ({ leaf := false, climb := false, fold := false } : QpChecks)),
            ("nopath", { climb := false }),
            ("nocanopy", { canopy := false }),
            ("nocount", { count := false })] do
          IO.FS.writeBinFile s!"{outDir}/vp_{name}_{tag}.sembook" (encodeSemBook (vpBook s!"vp_{name}_{tag}" r p ck))
      IO.println s!"VP {name}: enc={repr p.encoding} bound={p.isBound} stages={sts.length} powBits={r.powBits} hdr={qpHdr p.arena} txLanes={p.lanes.length}"
      for rg in book.regions.drop 2 do
        IO.println s!"  region {rg.src.name}: words={rg.circuit.numWords}, andRows={rg.circuit.andRows.length}, effects={rg.effects.length}, slots={rg.nslot}, fieldRows={rg.bx.length}"
  if only.isEmpty || only.contains "recursive_claim_fold" then
    let rbook := recursiveClaimFoldBook
    IO.FS.writeBinFile s!"{outDir}/recursive_claim_fold.sembook" (encodeSemBook rbook)
    IO.println s!"RECURSIVE_CLAIM_FOLD: regions={rbook.regions.length}"
    for rg in rbook.regions do
      IO.println s!"  region {rg.src.name}: words={rg.circuit.numWords}, andRows={rg.circuit.andRows.length}, effects={rg.effects.length}, slots={rg.nslot}, fieldRows={rg.bx.length}"

end PanZk.Zkvm.SemVmQueryPhase
