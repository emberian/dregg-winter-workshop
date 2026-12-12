import PanZk.Zkvm.SemVmTranscript

/-! # `PanZk.Zkvm.SemVmQueryPhase` — the `BinPcs` verifier as a `sem_vm` program

`Dsig.Spine.BinPcsVerify.verify` on one opening: the transcript (`SemVmTranscript`, its challenges
and the checked, sorted query list), then the query phase and the field checks.

`queryPhase` takes the sorted, deduplicated stage-`0` fiber indices, rebuilds every stage's opened
fibers (`rebuildGo`: a later stage's fibers are its sent symbols with the folds of the stage before
put back at the elided positions, `fill`), checks every stage's Merkle multi-opening
(`rootFromOpening`, the model's merge order: per level, a node with its partner or with the next
sibling) against the commitment root and the inner roots, and compares the last stage's folds with
the final codeword. After the query list's chain the entry runs, per stage `s`, two chains, then
the final codeword and the field checks.

* **Leaves** (region `3 + 2 s`), a lane per queried fiber of the stage: the fiber's symbols (stage
  `0`: base words; later: each symbol either the next sent symbol or, at a position the stage
  before queried, that fiber's fold), its leaf digest (TurboSHAKE256, domain `0x1A`), the queue's
  item `j`, checked to be `(2^h + q_j, digest)`, and the fiber's fold (`foldFiber`, `foldSP`)
  checked against the arena's `F_s[j]`, or for the last stage against the final codeword's entry
  `q_j`. A later stage's lane also derives its fiber index `q_j = prev[pp] >> k` from the first
  unconsumed index of the stage before and checks the arena's list entry `L_s[j]`.
* **Climb** (region `4 + 2 s`), a lane per Merkle node, in the model's merge order but on one
  queue: a lane takes the front item and, when the next item is its partner (`m = n ^ 1`), that one
  too, or else the next sibling of the proof, hashes the node (`hashNode`), and checks that the
  queue's next free item is `(n / 2, node)`. The lane whose node has index `1` compares it with the
  root (the stream's bytes the transcript absorbed) and checks that every sibling was used.
* **Final codeword** (region `3 + 2 S`, one lane, `fcwSrc`): `finalCodeword` of the absorbed final
  polynomial, checked against the arena's table the last stage's leaf lanes read.
* **Field checks** (region `4 + 2 S`, one lane, `fieldSrc`): `colsOk`, `sigmaOf`, the claim chain,
  `finalEvalOf`, `wEvalOf` and `sumcheckOk`.
* **Statement**: the entry returns, in the `ArenaHashPtr` mode, the cell of `stmtDigest root
  claims`, computed from the absorbed root and claims.

**What pins each read** (a read by position names some valid content unless the content is pinned):
* the queue's items: each is checked equal to the value the lane that writes it computes (a leaf
  lane, or the climb lane at that position), and read only at positions below the next free one;
* the stage lists: stage `0`'s is the transcript's checked list `s`; a later stage's entries are
  checked by the leaf lanes that derive them;
* the roots, the claims, the round messages, the fold terms, the final polynomial and the
  challenges: arena words of the stream `S` at compile-time offsets, the words the transcript chain
  absorbed or squeezed;
* the openings (base and sent symbols, siblings, their counts): by the Merkle checks against those
  roots, and the counts against the counts the lanes derive;
* the folds `F_s[i]`: checked by stage `s`'s leaf lane `i` to be its fiber's `foldFiber`;
* the codeword table: checked entry by entry by the final codeword's lane;
* the statement cells: checked by the entry against the digest it computes.

The chain heads are called by the entry with all their inputs, so each is pinned by the exec link,
and each later lane by the adjacent link to its predecessor's call. No static reads. -/

namespace PanZk.Zkvm.SemVmQueryPhase

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmTranscript
open Dsig.Spine.BinPcsVerify (lbl le64 Bytes hashNode climb climbOne climbAll rootFromOpening increasing)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.BinField (GF2_64 BinExt320)

set_option autoImplicit false

/-! ## 1. Layout -/

/-- A stage: its fold `k`, its tree's height `h`, the byte offset in the stream `S` of the root
its tree opens against (the commitment root for stage `0`, inner root `s - 1` after), the fold
round its first fold is (`step`, the folds of the stages before), and per fold round of the stage
the stream offsets of its challenges `(alpha_j, beta_j)` (five words each). -/
structure QpStage where
  k : Nat
  h : Nat
  rootPos : Nat
  step : Nat
  ab : List (Nat × Nat)
  deriving Repr

/-- The data offsets in `S` of the absorbs of `label` with `n` data bytes. -/
def labelData (s : Array SB) (label : String) (n : Nat) : List Nat :=
  let pat := (le64 (lbl label).length ++ lbl label ++ le64 n).map SB.c
  (List.range s.size).filterMap fun i =>
    if (List.range pat.length).all (fun j => sbAt s (i + j) == pat.getD j (.c 0)) then some (i + pat.length) else none

/-- The stream offsets of the challenges named `name`, in order: word `w` of refill `k`'s block is
at byte `refills[k] + 7 + 8 w` (after `"squeeze"`). -/
def chalPos (p : TxPlan) (name : String) : List Nat :=
  (p.chals.filter (·.name == name)).map fun c => p.refills.getD c.refill 0 + 7 + 8 * c.word

/-- The stages of row `r` over the transcript's plan. -/
def qpStages (r : Row) (p : TxPlan) : List QpStage :=
  let s := p.stream
  let roots := labelData s "binpcs/root0" 50 ++ labelData s "binpcs/inner_root" 50
  let d0 := r.shape.d0
  let as := chalPos p "alpha_j"
  let bs := chalPos p "beta_j"
  (List.range r.folds.length).map fun i =>
    let k := r.folds.getD i 0
    let step := (r.folds.take i).foldl (· + ·) 0
    let h := d0 - (step + k)
    ⟨k, h, roots.getD i 0, step, (List.range k).map fun l => (as.getD (step + l) 0, bs.getD (step + l) 0)⟩

/-- The arena past the transcript's: per stage four header cells from `hdr + 4 s`,
`(nbase, next)`, `(nsib, pSib)`, `(pSym, pQ)`, `(pL, pF)`, then `(nonce, pFC)` at `hdr + 4 S`.
`nbase`, `next`, `nsib` are the opening's counts. The lists, from the cells the header names:
the base words (stage `0`: fiber `j` at cells `pSym + j 2^(k-1)`) or the sent symbols (five words
each, symbol `e` at word `2 pSym + 5 e`); siblings at cells `pSib + 4 i` (seven words, the seventh
holding two bytes); the queue at cells `pQ + 4 i`, `(n, d0), (d1, d2), (d3, d4), (d5, d6)`; the
stage's list at cell `pL + j`, `(q_j, 0)` (stage `0` reads the transcript's `sCell` list); the
folds of the stage's fibers at cells `pF + 3 i` (five words; not read for the last stage); the
final codeword at cells `pFC + 3 i` (five words), `i < 2^(finalVars + logInvRate)`. -/
def qpHdr (ar : TxArena) : Nat := ar.kCell + 1

/-- Which checks the program makes (all; the tests switch one off to show that a refusal is that
check's). -/
structure QpChecks where
  leaf : Bool := true
  climb : Bool := true
  count : Bool := true
  sib : Bool := true
  nonce : Bool := true
  /-- A fiber's fold is the arena's (stages before the last) or the final codeword's at the fiber
  index (the last stage). -/
  fold : Bool := true
  /-- The arena's codeword table is the final polynomial's codeword. -/
  fcw : Bool := true
  /-- The column checks (`colsOk`). -/
  cols : Bool := true
  /-- The sum-check's end (`sumcheckOk`). -/
  sumcheck : Bool := true
  /-- The query phase runs (its chains and the final codeword). -/
  query : Bool := true
  deriving DecidableEq, Repr

/-! ## 2. Pieces -/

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

/-- `TurboSHAKE256(m, dom, 50)` of the words `m` (eight bytes each, little-endian): the digest's
seven words, the seventh masked to its two bytes. One permutation per 136-byte block; the domain
byte after the message, `0x80` at byte 135 of the last block. -/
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

/-- The 50-byte digest of `spongeState`: seven words, the seventh masked to its two bytes. -/
def spongeWords (m : List Nat) (dom : UInt8) : SP (List Nat) := do
  let z ← SP.const 0#64
  let st ← spongeState m dom
  let mask ← SP.const 0xFFFF#64
  let d6 ← SP.and (st.getD 6 z) mask
  return st.take 6 ++ [d6]

/-- `hashNode l r` of two digests (seven words each): one permutation. -/
def nodeHash (l r : List Nat) : SP (List Nat) := do
  let body ← (List.range 13).mapM (digest50BlockWord l r)
  let dom ← SP.const 0x1B00000000#64
  let w12 ← SP.xor (body.getD 12 0) dom
  let last ← SP.const 0x8000000000000000#64
  let z ← SP.const 0#64
  let out ← SP.perm (body.take 12 ++ [w12, z, z, z, last] ++ List.replicate 8 z)
  let mask ← SP.const 0xFFFF#64
  let o6 ← SP.and (out.getD 6 0) mask
  return out.take 6 ++ [o6]

/-- The `n` little-endian words of the stream from byte `p` on, read under `en` (the stream is
the arena from cell `0`, two words a cell). -/
def streamWords (en p n : Nat) : SP (List Nat) := do
  let z ← SP.const 0#64
  let w0 := p / 8
  let o := p % 8
  let off := w0 % 2
  let cb ← SP.const (BitVec.ofNat 64 (w0 / 2))
  let ws ← readCells en cb ((off + n + 1 + 1) / 2)
  let w := ws.drop off
  (List.range n).mapM fun i => do
    if o = 0 then pure (w.getD i z) else
      let a ← SP.shr (w.getD i z) (8 * o).toUInt8
      let b ← SP.shl (w.getD (i + 1) z) (64 - 8 * o).toUInt8
      SP.xor a b

/-- The 50 bytes of the stream from byte `p` on, as a digest's seven words, read under `en`. -/
def streamDigest (en p : Nat) : SP (List Nat) := do
  let d ← streamWords en p 7
  let z ← SP.const 0#64
  let mask ← SP.const 0xFFFF#64
  let d6 ← SP.and (d.getD 6 z) mask
  return d.take 6 ++ [d6]

/-- The field value of the stream's 40 bytes from byte `p` (`BinExt::from_bytes`), read under `en`. -/
def streamExt (en p : Nat) : SP Nat := do
  let ws ← streamWords en p 5
  SP.extFromWords ws

/-- A `GF(2^64)` element as a constant field value (`ofLimb0`). -/
def gfE (c : GF2_64) : BinExt320 := BinExt320.ofWords c.val 0 0 0 0

/-- **`foldFiber`** on the field values `syms` (the fiber's `2^k` symbols) at fiber index `q` (a
word, `q < 2^h`), with the stage's challenges `ab` (field values) from fold round `step`.
`foldPair lo hi x y a b = lo + (x + a + b y)(lo + hi)`, where at level `loc` (`m = k - 1 - loc`)
pair `u` has `x = twiddle(step + loc, q 2^m + u)` and `y = point(step + loc + 1, q 2^m + u)`. Both
are `GF(2)`-linear in the index's bits and `u < 2^m`, so `x = X(q) + twiddle(.., u)` and
`y = Y(q) + point(.., u)` with `X(q) = Σ_i q_i T[i + m]`, `Y(q) = Σ_i q_i P[i + m]` (`T` the step's
twiddle basis, `P` the next step's after a `1`): over the bits of `q` as field values these are
linear forms with constant coefficients. A level costs one product `b · Y(q)` and one per pair. -/
def foldSP (tws : Array (List GF2_64)) (step k h q : Nat) (ab : List (Nat × Nat)) (syms : List Nat) :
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
    let tb := tws.getD st []
    let pb := GF2_64.ofNat 1 :: tws.getD (st + 1) []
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

/-- The stage's challenges as field values, read from the stream. -/
def stageChals (en : Nat) (st : QpStage) : SP (List (Nat × Nat)) :=
  st.ab.mapM fun (pa, pb) => do
    let a ← streamExt en pa
    let b ← streamExt en pb
    return (a, b)

/-- A mask, set when the field value `f` is not the five words at cell `pF + 3 i`. -/
def foldBad (pF i f : Nat) : SP Nat := do
  let one ← SP.const 1#64
  let i2 ← SP.shl i 1
  let i3 ← SP.add i2 i
  let fa ← SP.add pF i3
  let fw ← readCells one fa 3
  let ws ← SP.extToWords f
  neqWords (fw.take 5) ws

/-! ## 3. The regions -/

/-- Stage `0`'s leaf lane `j` of `K = arg1` (region `3`), carried `pSym, pQ, pF`: fiber index
`q = s_j` (the transcript's list), the fiber's `2^k` base words, its leaf digest, queue item `j`
checked to be `(2^h + q, digest)`, and the fiber's fold (`foldFiber`) checked against the arena's
`F[j]` (or, when stage `0` is the last, the final codeword's entry `q`, `pF` then `pFC`). Returns `K`
from the last lane. -/
def leaf0Src (ar : TxArena) (tws : Array (List GF2_64)) (st : QpStage) (last : Bool) (ck : QpChecks) :
    SemSrc := SP.regionC 3 "binpcs_leaf0" 1 3 do
  let one ← SP.const 1#64
  let selfId ← SP.const 3#64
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
  let d ← spongeWords fib 0x1A
  let n ← SP.addK q (BitVec.ofNat 64 (2 ^ st.h))
  let qo ← SP.shl j 2
  let qc ← SP.add pQ qo
  let item ← readCells one qc 4
  let bad ← neqWords item (n :: d)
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

/-- A later stage's leaf lane `j` (region `rid`), `Kprev = arg1`; carried `pp, ep` (the next
unconsumed index of the stage before, the next sent symbol), `pPrev, pF` (the stage before's list
and folds), `pL, pExt, pQ` (this stage's list, sent symbols, queue) and `next` (the sent symbols'
count). The fiber index is `q = prev[pp] >> k`, checked against `L[j]`; symbol `t` of the fiber is
the fold `F[pp]` if `prev[pp] = q 2^k + t` (and `pp` moves on), else the sent symbol `ep` (and `ep`
moves on). Queue item `j` is checked to be `(2^h + q, digest)`, and the fiber's fold against the
arena's `F'[j]` at `pFo` (for the last stage, the final codeword's entry `q`). The last lane (every
index of the stage before consumed) checks that the sent symbols were exactly `next`. Returns the
lane count. -/
def leafSrc (rid : Nat) (tws : Array (List GF2_64)) (st : QpStage) (last : Bool) (ck : QpChecks) : SemSrc :=
    SP.regionC rid s!"binpcs_leaf{(rid - 3) / 2}" 1 9 do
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
    let pp2 ← SP.shl pp 1
    let pp3 ← SP.add pp2 pp
    let fa ← SP.add pF pp3
    let fw ← readCells hit fa 3
    let ep4 ← SP.shl ep 2
    let ep5 ← SP.add ep4 ep
    let wa ← SP.add ext2 ep5
    let ca ← SP.shr wa 1
    let ew ← readCells miss ca 3
    let sym ← (List.range 5).mapM fun i => do
      let e ← SP.mux wa (ew.getD (i + 1) z) (ew.getD i z)
      SP.mux hit (fw.getD i z) e
    syms := syms ++ sym
    pp ← SP.sub pp hit
    ep ← SP.sub ep miss
  let d ← spongeWords syms 0x1A
  let n ← SP.addK q (BitVec.ofNat 64 (2 ^ st.h))
  let qo ← SP.shl j 2
  let qc ← SP.add pQ qo
  let item ← readCells one qc 4
  let badQ ← neqWords item (n :: d)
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

/-- A climb lane (region `rid`): `hp = arg0`, `tp = arg1` (the queue's front and next free item),
carried `sp, pQ, pSib, nsib`. Front item `a = Q[hp]`; if `hp + 1 < tp` and `Q[hp + 1]` is `a`'s
partner, the node is `H(a, Q[hp + 1])`; else it needs sibling `sp < nsib` (its seventh word two
bytes), `H(a, sib)` for an even index, `H(sib, a)` for an odd one. `Q[tp]` must be
`(n_a / 2, node)`. At index `1` the node must be the stream's root at `rootPos` and every sibling
used; else the next lane continues. -/
def climbSrc (rid : Nat) (st : QpStage) (ck : QpChecks) : SemSrc :=
    SP.regionC rid s!"binpcs_climb{(rid - 4) / 2}" 1 4 do
  let one ← SP.const 1#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let z ← SP.const 0#64
  let hp ← SP.arg0
  let tp ← SP.arg1
  let sp ← SP.carryIn 0
  let pQ ← SP.carryIn 1
  let pSib ← SP.carryIn 2
  let nsib ← SP.carryIn 3
  let h4 ← SP.shl hp 2
  let ha ← SP.add pQ h4
  let a ← readCells one ha 4
  let hp1 ← SP.addK hp 1#64
  let hasB ← SP.ltu hp1 tp
  let hb ← SP.addK ha 4#64
  let b ← readCells hasB hb 4
  let n := a.getD 0 z
  let n1 ← SP.xor n one
  let same ← SP.eq (b.getD 0 z) n1
  let merge ← SP.and hasB same
  let single ← SP.not merge
  let sOk ← SP.ltu sp nsib
  let nsOk ← SP.not sOk
  let badS1 ← SP.and single nsOk
  let s4 ← SP.shl sp 2
  let sa ← SP.add pSib s4
  let s ← readCells single sa 4
  let hiS ← SP.shr (s.getD 6 z) 16
  let badS2 ← SP.neZero hiS
  let odd ← SP.bit0 n
  let ad := (a.drop 1).take 7
  let bd := (b.drop 1).take 7
  let sd := s.take 7
  let l ← (List.range 7).mapM fun i => do
    let x ← SP.mux odd (sd.getD i z) (ad.getD i z)
    SP.mux merge (ad.getD i z) x
  let r ← (List.range 7).mapM fun i => do
    let x ← SP.mux odd (ad.getD i z) (sd.getD i z)
    SP.mux merge (bd.getD i z) x
  let out ← nodeHash l r
  let on ← SP.shr n 1
  let t4 ← SP.shl tp 2
  let ta ← SP.add pQ t4
  let t ← readCells one ta 4
  let badT ← neqWords t (on :: out)
  let fin ← SP.eq on one
  let more ← SP.not fin
  let hpn ← SP.sub hp1 merge
  let spn ← SP.sub sp single
  let tp1 ← SP.addK tp 1#64
  let root ← streamDigest fin st.rootPos
  let badR ← neqWords root out
  let badN ← neqWords [spn] [nsib]
  let badF0 ← SP.or badR (if ck.sib then badN else z)
  let badF ← SP.and badF0 fin
  let bad ← orAll ([badS1, badS2, badF] ++ (if ck.climb then [badT] else []))
  SP.trapIf bad
  let rr ← SP.callNext more selfId hpn tp1 [spn, pQ, pSib, nsib]
  SP.mux more rr one

/-- The final polynomial's shape for the codeword: `finalVars`, `logInvRate`, the fold round of
the codeword's first step (`totalFolds`), and the stream offset of the absorbed coefficients. -/
structure FcShape where
  fv : Nat
  lir : Nat
  tf : Nat
  finPos : Nat
  deriving Repr

def fcShape (r : Row) (p : TxPlan) : FcShape :=
  ⟨r.finalVars, r.logInvRate, r.shape.totalFolds,
    (labelData p.stream "binpcs/final" (40 * (2 ^ r.finalVars + 1))).headD 0⟩

/-- Terms of a linear form with the same slot merged (their coefficients added). -/
def mergeTerms (ts : List (Nat × BinExt320)) : List (Nat × BinExt320) :=
  ts.foldl (fun acc (x, k) =>
    match acc.find? (·.1 == x) with
    | some _ => acc.map fun (y, c) => if y == x then (y, c + k) else (y, c)
    | none => acc ++ [(x, k)]) []

/-- **`finalCodeword`** (region `rid`, one lane, `pFC = arg0`): the `2^finalVars + 1` coefficients
from the stream (the words the transcript absorbed), put in the codeword's order (`bitRev`), and
the `finalVars + 1` layers of `fcLayer`, `lo = a + tw · o`, `hi = lo + o` with the constant
twiddles as coefficients of the linear forms. Every `mat` layers each value is made one slot (a
product by `1`), so a linear form has at most `2^mat` terms. Entry `i` must be the five words at
cell `pFC + 3 i`: the table the last stage's leaf lanes read at their fiber index. -/
def fcwSrc (rid : Nat) (tws : Array (List GF2_64)) (fs : FcShape) (mat : Nat) (ck : QpChecks) : SemSrc :=
    SP.regionC rid "binpcs_fcw" 1 0 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let pFC ← SP.arg0
  let nf := 2 ^ fs.fv + 1
  let ws ← streamWords one fs.finPos (5 * nf)
  let fin ← (List.range nf).mapM fun c => SP.extFromWords ((ws.drop (5 * c)).take 5)
  let vars := fs.fv + 1
  let dF := fs.fv + fs.lir
  let rep := 2 ^ (dF - vars)
  let oneE ← SP.extConst 1
  -- each entry a linear form over slots, kept as terms here and emitted only when made a slot; a
  -- position past the coefficients (`bitRev` of `vars` bits reaches `2^vars > 2^finalVars + 1`) is `0`
  let mut cur : Array (List (Nat × BinExt320)) := (List.range (2 ^ dF)).toArray.map fun i =>
    let c := Dsig.Spine.BinPcsVerify.bitRev (i / rep) vars
    if c < nf then [(fin.getD c 0, 1)] else []
  for (s, li) in (List.range vars).reverse.zip (List.range vars) do
    let step := fs.tf + s
    let half := 2 ^ (dF - s - 1)
    let mut nxt := cur
    for blk in List.range (2 ^ dF / (2 * half)) do
      let base := blk * (2 * half)
      for j in List.range half do
        let a := cur.getD (base + j) []
        let o := cur.getD (base + half + j) []
        let tw := gfE (Dsig.Spine.BinPcsVerify.twiddle tws step j)
        nxt := (nxt.set! (base + 2 * j) (mergeTerms (a ++ o.map fun (x, k) => (x, tw * k)))).set!
          (base + 2 * j + 1) (mergeTerms (a ++ o.map fun (x, k) => (x, (tw + 1) * k)))
    cur := nxt
    if (li + 1) % mat = 0 ∧ li + 1 < vars then
      cur ← cur.mapM fun ts => do
        let x ← SP.extLinC 0 (ts.map fun (y, k) => (y, 0, k))
        let m ← SP.extMul x oneE
        pure [(m, 1)]
  let outs ← cur.mapM fun ts => SP.extLinC 0 (ts.map fun (y, k) => (y, 0, k))
  let mut bads : List Nat := []
  for i in List.range (2 ^ dF) do
    let ic ← if i = 0 then pure pFC else SP.addK pFC (BitVec.ofNat 64 (3 * i))
    let fw ← readCells one ic 3
    let ew ← SP.extToWords (outs.getD i 0)
    let b ← neqWords (fw.take 5) ew
    bads := bads ++ [b]
  let bad ← orAll bads
  SP.trapIf (if ck.fcw then bad else z)
  return one

/-! ## 4. The rest of `verify`'s field checks

`colsOk`, `sigmaOf`, the sum-check's claim chain (`claimGo`), `finalEvalOf`, `wEvalOf` and
`sumcheckOk`, on the words the transcript absorbed (the claims, the lanes, the round messages, the
fold terms, the final polynomial) and the challenges it squeezed (`eta`, `alpha`, the fold rounds'
`(alpha_j, beta_j)`, the tail rounds' `r_j`), all at compile-time stream offsets. -/

/-- Where `verify`'s field inputs are in the stream. -/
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
  eta : Nat
  alpha : Nat
  as : List Nat
  bs : List Nat
  rs : List Nat
  deriving Repr

def fdShape (r : Row) (p : TxPlan) : FdShape :=
  let s := p.stream
  let lanes := labelData s "binpcs/lanes" (64 * 40)
  ⟨lanes.length, r.bitVars, r.shape.wordVars, r.shape.totalFolds, r.finalVars,
    labelData s "binpcs/point" (40 * r.bitVars), labelData s "binpcs/value" 40, lanes,
    labelData s "binpcs/sumcheck" 80, labelData s "binpcs/fold_terms" 80,
    (labelData s "binpcs/final" (40 * (2 ^ r.finalVars + 1))).headD 0,
    (chalPos p "eta").headD 0, (chalPos p "alpha").headD 0, chalPos p "alpha_j", chalPos p "beta_j",
    chalPos p "r_j"⟩

/-- A mask, set when the field value `x` is not zero. -/
def extNonZero (x : Nat) : SP Nat := do
  let ws ← SP.extToWords x
  let o ← orAll ws
  SP.neZero o

/-- The multilinear extension at `rs` of the values `v` (`mle`, `mleEval`): variable `0` first,
`v'[j] = v[2j] + r (v[2j] + v[2j+1])`, a product per pair. -/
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

/-- `hypercube_monomial_transform` (`hcTransform`): sums only. -/
def hcSP (v : List Nat) : SP (List Nat) := do
  let mut cur := v
  for lg in List.range v.length.log2 do
    let half := 2 ^ lg
    let mut nxt : List Nat := []
    for blk in List.range (cur.length / (2 * half)) do
      let b := (cur.drop (blk * 2 * half)).take (2 * half)
      let hi ← (List.range half).mapM fun j => SP.extAdd (b.getD (half + j) 0) (b.getD j 0)
      nxt := nxt ++ b.take half ++ hi
    cur := nxt
  return cur

/-- The `64 × 64` bit transpose: word `b` of the result has bit `u` = bit `b` of word `u`
(six rounds of masked swaps). -/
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

/-- `frobCoeffs`' tables as linear forms over the powers of `alpha` (`pows`, `alpha^u` for
`u < 64` then `alpha^(64 v)` for `v < 5`): `sTab[a] = Σ_u dual_u^(2^a) alpha^u` and
`tTab[b] = Σ_{(v, d) ∈ dualYFrob b} Y^d alpha^(64 v)`, all with constant coefficients. -/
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

/-- **The field checks** (region `rid`, one lane): per claim the column check
`laneDot(z[..6], lanes) = v`; `sigma = Σ_k alpha^k row_k` (Horner) with `row_k` bit `k` of the 64
combined lanes `Σ_i eta^i lanes_i[u]` (a bit transpose of their limbs); the claim chain from
`sigma` (a fold round `c0 + (c + c2 + c2 a) a + b (e0 + e1 a)`, a tail round without the `b`
term); `P_low~(r_tail)` (`hcTransform`, then the multilinear extension); `W~(r')` (per claim `i`,
`Σ_{i' < 320} tTab[i' mod 5] sTab[i' mod 64] (eta^i)^(2^i') Π_t (1 + r'_t + z_t^(2^i'))`, the
Frobenius powers free); and the sum-check's end `claim = P_low~(r_tail) W~(r')`. -/
def fieldSrc (rid : Nat) (fd : FdShape) (ck : QpChecks) : SemSrc := SP.regionC rid "binpcs_field" 1 0 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let eta ← streamExt one fd.eta
  let alpha ← streamExt one fd.alpha
  let mut badCols : List Nat := []
  let mut lanesE : List (List Nat) := []
  let mut lanesW : List (List Nat) := []
  let mut zs : List (List Nat) := []
  for i in List.range fd.K do
    let zi ← (List.range fd.bitVars).mapM fun t => streamExt one (fd.points.getD i 0 + 40 * t)
    let v ← streamExt one (fd.values.getD i 0)
    let lw ← streamWords one (fd.lanes.getD i 0) 320
    let le ← (List.range 64).mapM fun u => SP.extFromWords ((lw.drop (5 * u)).take 5)
    let d ← mleSP le (zi.take 6)
    let dv ← SP.extAdd d v
    let b ← extNonZero dv
    badCols := badCols ++ [b]
    lanesE := lanesE ++ [le]
    lanesW := lanesW ++ [lw]
    zs := zs ++ [zi]
  -- the combined lanes' words
  let combW ← if fd.K = 1 then pure (lanesW.headD []) else do
    let mut ep := eta
    let mut comb := lanesE.headD []
    for i in (List.range fd.K).drop 1 do
      let li := lanesE.getD i []
      let terms ← (List.range 64).mapM fun u => SP.extMul ep (li.getD u 0)
      comb ← (List.range 64).mapM fun u => SP.extAdd (comb.getD u 0) (terms.getD u 0)
      if i + 1 < fd.K then ep ← SP.extMul ep eta
    let ws ← comb.mapM SP.extToWords
    pure ws.flatten
  -- rows `k = 64 l + b`: bit `u` is bit `b` of limb `l` of combined lane `u`
  let mut rows : List Nat := []
  for l in List.range 5 do
    let t ← transpose64 ((List.range 64).map fun u => combW.getD (5 * u + l) 0)
    rows := rows ++ t
  let mut sig ← SP.extFromWords [rows.getD 319 0, z, z, z, z]
  for k in (List.range 319).reverse do
    let m ← SP.extMul sig alpha
    let rk ← SP.extFromWords [rows.getD k 0, z, z, z, z]
    sig ← SP.extAdd m rk
  -- the claim chain
  let mut c := sig
  let mut rp : List Nat := []
  for i in List.range fd.wv do
    let c0 ← streamExt one (fd.sc.getD i 0)
    let c2 ← streamExt one (fd.sc.getD i 0 + 40)
    let a ← streamExt one (if i < fd.tf then fd.as.getD i 0 else fd.rs.getD (i - fd.tf) 0)
    rp := rp ++ [a]
    let c2a ← SP.extMul c2 a
    let s ← SP.extLin 0 [(c, 0), (c2, 0), (c2a, 0)]
    let sa ← SP.extMul s a
    if i < fd.tf then
      let b ← streamExt one (fd.bs.getD i 0)
      let e0 ← streamExt one (fd.terms.getD i 0)
      let e1 ← streamExt one (fd.terms.getD i 0 + 40)
      let e1a ← SP.extMul e1 a
      let e ← SP.extAdd e0 e1a
      let be ← SP.extMul b e
      c ← SP.extLin 0 [(c0, 0), (sa, 0), (be, 0)]
    else
      c ← SP.extAdd c0 sa
  -- `P_low~(r_tail)`
  let nlo := 2 ^ fd.fv
  let fw ← streamWords one fd.finPos (5 * nlo)
  let flo ← (List.range nlo).mapM fun j => SP.extFromWords ((fw.drop (5 * j)).take 5)
  let mono ← hcSP flo
  let fe ← mleSP mono (rp.drop fd.tf)
  -- `W~(r')`
  let oneE ← SP.extConst 1
  let mut pows : List Nat := [oneE, alpha]
  for _ in List.range 62 do
    let x ← SP.extMul (pows.getD (pows.length - 1) 0) alpha
    pows := pows ++ [x]
  let a64 ← SP.extLinC 0 [(pows.getD 32 0, 1, 1)]
  let a128 ← SP.extLinC 0 [(pows.getD 32 0, 2, 1)]
  let a192 ← SP.extMul a128 a64
  let a256 ← SP.extLinC 0 [(pows.getD 32 0, 3, 1)]
  let (sTab0, tTab) ← frobTabs pows [oneE, a64, a128, a192, a256]
  -- each `sTab[a]` made one slot once, so the 320 products by it name one slot each
  let sTab ← sTab0.mapM fun x => SP.extMul x oneE
  let opr ← rp.mapM fun r => SP.extLin 1 [(r, 0)]
  let mut w := oneE
  let mut wsum : List Nat := []
  for i in List.range fd.K do
    -- `z_t^(2^i')` and `w^(2^i')` one Frobenius step at a time (the emitter's constants stay cheap)
    let mut zf := (zs.getD i []).drop 6
    let mut wf := w
    let mut prods : Array Nat := Array.replicate 320 0
    for i' in List.range 320 do
      if 0 < i' then
        zf ← zf.mapM fun x => SP.extLinC 0 [(x, 1, 1)]
        wf ← SP.extLinC 0 [(wf, 1, 1)]
      let mut p := wf
      for t in List.range fd.wv do
        let f ← SP.extLinC 0 [(opr.getD t 0, 0, 1), (zf.getD t 0, 0, 1)]
        p ← if i = 0 ∧ t = 0 then pure f else SP.extMul p f
      prods := prods.set! i' p
    for b in List.range 5 do
      let inner ← (List.range 64).mapM fun a =>
        let i' := (List.range 320).find? (fun x => x % 5 = b ∧ x % 64 = a) |>.getD 0
        SP.extMul (sTab.getD a 0) (prods.getD i' 0)
      let isum ← SP.extLinC 0 (inner.map fun x => (x, 0, 1))
      let tb ← SP.extMul (tTab.getD b 0) isum
      wsum := wsum ++ [tb]
    if i + 1 < fd.K then w ← SP.extMul w eta
  let wv ← SP.extLinC 0 (wsum.map fun x => (x, 0, 1))
  let rhs ← SP.extMul fe wv
  let diff ← SP.extAdd c rhs
  let badS ← extNonZero diff
  let bad ← orAll ((if ck.cols then badCols else []) ++ (if ck.sumcheck then [badS] else []))
  SP.trapIf bad
  return one

/-! ## 5. The statement, and the entry

The program's statement is the commitment root and the claims: the entry returns, in the
`ArenaHashPtr` mode, the cells `dC, dC + 1` holding `stmtDigest root claims`, the TurboSHAKE256
digest (domain `0x2E`, 32 bytes) of the root (its 50 bytes and six zeros) and per claim its
point's and value's bytes, computed from the stream's words, the words the transcript absorbed.
The row, the protocol label and the claim count are the program's constants. -/

def stmtDomain : UInt8 := 0x2E

/-- The bytes the statement digest hashes. -/
def stmtBytes (root : Bytes) (claims : List (List Dsig.Spine.BinPcsVerify.E × Dsig.Spine.BinPcsVerify.E)) :
    Bytes :=
  root ++ List.replicate 6 0 ++
    claims.flatMap fun cl => Dsig.Spine.BinPcsVerify.extsBytes cl.1 ++ Dsig.Spine.BinPcsVerify.extBytes cl.2

/-- The statement digest: what an accepting run exposes as its root. -/
def stmtDigest (root : Bytes) (claims : List (List Dsig.Spine.BinPcsVerify.E × Dsig.Spine.BinPcsVerify.E)) :
    Bytes :=
  Dsig.Emit.turboShake256List (stmtBytes root claims) stmtDomain 32

/-- The statement digest's cell: the even cell after the header and the nonce cell. -/
def stmtCell (ar : TxArena) (nStages : Nat) : Nat := (qpHdr ar + 4 * nStages + 2) / 2 * 2

/-- The statement digest's four words, computed from the stream (`rootPos` the root's offset). -/
def stmtWords (fd : FdShape) (rootPos : Nat) : SP (List Nat) := do
  let one ← SP.const 1#64
  let root ← streamDigest one rootPos
  let mut m := root
  for i in List.range fd.K do
    let pw ← streamWords one (fd.points.getD i 0) (5 * fd.bitVars)
    let vw ← streamWords one (fd.values.getD i 0) 5
    m := m ++ pw ++ vw
  let st ← spongeState m stmtDomain
  return st.take 4

/-- The query phase in the entry, after the query list's chain (`K` its length): per stage, the
header, the counts the model checks (`nbase = K 2^k` and `next = 0` at stage `0`; `nbase = 0`
later, `next` checked by the last leaf lane), the leaf chain, then the climb chain on the queue's
`K_s` leaves; with `pow_bits = 0`, the nonce `0`. -/
def qpEntry (ar : TxArena) (sts : List QpStage) (fd : FdShape) (powBits : Nat) (ck : QpChecks) (kk : Nat)
    (_r : Nat) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let hdr := qpHdr ar
  let dc ← SP.const (BitVec.ofNat 64 (stmtCell ar sts.length))
  let dw ← readCells one dc 2
  let sw ← stmtWords fd ((sts.headD ⟨0, 0, 0, 0, []⟩).rootPos)
  let badD ← neqWords dw sw
  let nc ← SP.const (BitVec.ofNat 64 (hdr + 4 * sts.length))
  let (nonce, pFC) ← SP.consRead one nc
  let fieldId ← SP.const (BitVec.ofNat 64 (4 + 2 * sts.length))
  let _ ← SP.callC one fieldId z z []
  let qOn ← SP.const (if ck.query then 1#64 else 0#64)
  let fcwId ← SP.const (BitVec.ofNat 64 (3 + 2 * sts.length))
  let _ ← SP.callC qOn fcwId pFC z []
  let mut kPrev := kk
  let mut pPrev ← SP.const (BitVec.ofNat 64 ar.sCell)
  let mut pFprev := z
  let mut bads : List Nat := []
  for (st, s) in sts.zip (List.range sts.length) do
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
    let leafId ← SP.const (BitVec.ofNat 64 (3 + 2 * s))
    let climbId ← SP.const (BitVec.ofNat 64 (4 + 2 * s))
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
    let _ ← SP.callC qOn climbId z kS [z, pQ, pSib, nsib]
    kPrev := kS
    -- stage `0`'s list is the transcript's `s` (cells `sCell + j`); a later stage's is `L_s`
    if s > 0 then pPrev := pL
    pFprev := pF
  if powBits = 0 then
    let b ← neqWords [nonce] [z]
    if ck.nonce then bads := bads ++ [b]
  let bad ← orAll ((if ck.count ∧ ck.query then bads else bads.drop sts.length) ++ [badD])
  SP.trapIf bad
  return dc

/-- The verifier program, for row `r`: the transcript, the query phase (per stage the leaf and
climb chains), the final codeword and the field checks; `mat` is the final codeword's layers
between materializations. -/
def vpBook (name : String) (r : Row) (p : TxPlan) (ck : QpChecks := {}) (mat : Nat := 4) : SemBook :=
  let sts := qpStages r p
  let tws := Dsig.Spine.BinPcsVerify.twBases r.shape.d0 (r.shape.wordVars + 1)
  let n := sts.length
  { name, hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := [txEntrySrc p.lanes.length p.arena p.nq (qpEntry p.arena sts (fdShape r p) r.powBits ck),
        txSrc p.lanes.length p.table, qSrc p.arena p.nq] ++
      ((sts.zip (List.range n)).flatMap fun (st, s) =>
        [if s = 0 then leaf0Src p.arena tws st (n = 1) ck else leafSrc (3 + 2 * s) tws st (s + 1 = n) ck,
          climbSrc (4 + 2 * s) st ck]) ++
      [fcwSrc (3 + 2 * n) tws (fcShape r p) mat ck, fieldSrc (4 + 2 * n) (fdShape r p) ck] }

/-! ## 6. The climb on one queue is the model's multi-opening

A climb lane takes the queue's front item and, when the next item is its partner, that one too, or
else the next sibling (`qstep`); the chain runs until a node of index `1` (`qrun`), and the program
accepts when that node is the root and no sibling is left. `qrun_iff_rootFromOpening`: on the
leaves the transcript's list gives (nonempty, strictly increasing, below `2^h`), that is exactly
`rootFromOpening h leaves sibs = some root`. The queue holds one level after another; a level's
last item never pairs with the next level's first (their indices have different lengths), so the
lanes of a level do what `climb` does to it (`qrun_climb`, `qrun_climb_none`). -/

abbrev Item := Nat × Bytes

/-- One climb lane: the queue's rest, the node, the siblings left. -/
def qstep : List Item → List Bytes → Option (List Item × Item × List Bytes)
  | [], _ => none
  | [(n, d)], sibs => (climbOne n d sibs).map fun (x, s) => ([], x, s)
  | (n, d) :: (m, e) :: rest, sibs =>
    if m == n ^^^ 1 then some (rest, (n / 2, hashNode d e), sibs)
    else (climbOne n d sibs).map fun (x, s) => ((m, e) :: rest, x, s)

/-- The climb chain: lanes until a node of index `1`; its digest and the siblings left. -/
def qrun : Nat → List Item → List Bytes → Option (Bytes × List Bytes)
  | 0, _, _ => none
  | f + 1, q, sibs => match qstep q sibs with
    | none => none
    | some (rest, x, s) => if x.1 = 1 then some (x.2, s) else qrun f (rest ++ [x]) s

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

/-- Every index in `[2^j, 2^(j+1))`: a level of the tree, `j` levels above the root. -/
def InLvl (j : Nat) (l : List Item) : Prop := ∀ x ∈ l, 2 ^ j ≤ x.1 ∧ x.1 < 2 ^ (j + 1)

theorem qrun_mono : ∀ (f g : Nat) (q : List Item) (s : List Bytes) (r : Bytes × List Bytes),
    qrun f q s = some r → qrun (f + g) q s = some r
  | 0, _, _, _, _, h => by simp [qrun] at h
  | f + 1, g, q, s, r, h => by
    rw [show f + 1 + g = (f + g) + 1 by omega]
    simp only [qrun] at h ⊢
    split at h
    · exact absurd h (by simp)
    · rename_i rest x s' _
      split at h
      · simp [*] at h ⊢
      · simp only [*, ↓reduceIte]; exact qrun_mono f g _ _ _ h

theorem climbOne_fst {n : Nat} {d : Bytes} {sibs : List Bytes} {x : Item} {s : List Bytes}
    (h : climbOne n d sibs = some (x, s)) : x.1 = n / 2 := by
  cases sibs with
  | nil => simp [climbOne] at h
  | cons t ts =>
    simp only [climbOne, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; rfl

/-- **A level's lanes do what `climb` does to it**: from the queue `L ++ R` (`L` a level `j + 1`,
`R` the next level's items so far), the `|L'|` lanes leave `R ++ L'`. -/
theorem qrun_climb (j : Nat) (hj : 1 ≤ j) : ∀ (L R : List Item) (sibs : List Bytes) (L' : List Item)
    (s : List Bytes) (f : Nat), InLvl (j + 1) L → InLvl j R → climb L sibs = some (L', s) →
    qrun (f + L'.length) (L ++ R) sibs = qrun f (R ++ L') s
  | [], R, sibs, L', s, f, _, _, h => by
    simp only [climb, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | [(n, d)], R, sibs, L', s, f, hL, hR, h => by
    simp only [climb, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, s1⟩, hc, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    have hn := hL (n, d) (by simp)
    have hx := climbOne_fst hc
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have h2 : 2 ≤ 2 ^ j := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj; simpa using this
    have hx1 : x.1 ≠ 1 := by simp only at hn; omega
    cases R with
    | nil => simp [qrun, qstep, hc, hx1]
    | cons y R =>
      have hy := hR y (by simp)
      have hne : (y.1 == n ^^^ 1) = false := by
        simp only at hn; rw [xor_one]; simp only [beq_eq_false_iff_ne, ne_eq]; omega
      obtain ⟨m, e⟩ := y
      simp only at hne
      simp [qrun, qstep, hne, hc, hx1]
  | (n, d) :: (m, e) :: rest, R, sibs, L', s, f, hL, hR, h => by
    have hn := hL (n, d) (by simp)
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have h2 : 2 ≤ 2 ^ j := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj; simpa using this
    simp only at hn
    have hLr : InLvl (j + 1) rest := fun x hx => hL x (by simp [hx])
    have hLt : InLvl (j + 1) ((m, e) :: rest) := fun x hx => hL x (by simp_all)
    simp only [climb] at h
    by_cases hm : (m == n ^^^ 1) = true
    · simp only [hm, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨⟨l, s1⟩, hc, he⟩ := h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have hR' : InLvl j (R ++ [(n / 2, hashNode d e)]) := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hR x hx
        · simp only; omega
      have ih := qrun_climb j hj rest (R ++ [(n / 2, hashNode d e)]) sibs l s1 f hLr hR' hc
      have hx1 : n / 2 ≠ 1 := by omega
      rw [show f + ((n / 2, hashNode d e) :: l).length = (f + l.length) + 1 by simp; omega]
      simp only [List.cons_append, qrun, qstep, hm, ↓reduceIte, hx1]
      rw [List.append_assoc, ih]; simp
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      cases hc1 : climbOne n d sibs with
      | none => simp [hc1] at h
      | some p =>
        obtain ⟨x, s1⟩ := p
        rw [hc1] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨l, s2⟩, hc, he⟩ := h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        have hx := climbOne_fst hc1
        have hR' : InLvl j (R ++ [x]) := by
          intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hR y hy
          · rw [hx]; omega
        have ih := qrun_climb j hj ((m, e) :: rest) (R ++ [x]) s1 l s2 f hLt hR' hc
        have hx1 : x.1 ≠ 1 := by omega
        have hm' : (m == n ^^^ 1) = false := by simpa using hm
        rw [show f + (x :: l).length = (f + l.length) + 1 by simp; omega]
        simp only [List.cons_append, qrun, qstep, hm', Bool.false_eq_true, ↓reduceIte, hc1,
          Option.map_some, hx1]
        have hq : (m, e) :: (rest ++ R ++ [x]) = ((m, e) :: rest) ++ (R ++ [x]) := by simp
        rw [hq, ih]; simp

/-- A level the climb refuses (a sibling missing) is refused by its lanes. -/
theorem qrun_climb_none (j : Nat) (hj : 1 ≤ j) : ∀ (L R : List Item) (sibs : List Bytes) (f : Nat),
    InLvl (j + 1) L → InLvl j R → climb L sibs = none → qrun f (L ++ R) sibs = none
  | [], _, _, _, _, _, h => by simp [climb] at h
  | [(n, d)], R, sibs, f, hL, hR, h => by
    simp only [climb, Option.map_eq_none_iff] at h
    have hn := hL (n, d) (by simp)
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have h2 : 2 ≤ 2 ^ j := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj; simpa using this
    cases f with
    | zero => simp [qrun]
    | succ f =>
      cases R with
      | nil => simp [qrun, qstep, h]
      | cons y R =>
        have hy := hR y (by simp)
        have hne : (y.1 == n ^^^ 1) = false := by
          simp only at hn; rw [xor_one]; simp only [beq_eq_false_iff_ne, ne_eq]; omega
        obtain ⟨m, e⟩ := y
        simp only at hne
        simp [qrun, qstep, hne, h]
  | (n, d) :: (m, e) :: rest, R, sibs, f, hL, hR, h => by
    have hn := hL (n, d) (by simp)
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have h2 : 2 ≤ 2 ^ j := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj; simpa using this
    simp only at hn
    have hLr : InLvl (j + 1) rest := fun x hx => hL x (by simp [hx])
    have hLt : InLvl (j + 1) ((m, e) :: rest) := fun x hx => hL x (by simp_all)
    cases f with
    | zero => simp [qrun]
    | succ f =>
    simp only [climb] at h
    by_cases hm : (m == n ^^^ 1) = true
    · simp only [hm, ↓reduceIte, Option.map_eq_none_iff] at h
      have hR' : InLvl j (R ++ [(n / 2, hashNode d e)]) := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hR x hx
        · simp only; omega
      have hx1 : n / 2 ≠ 1 := by omega
      simp only [List.cons_append, qrun, qstep, hm, ↓reduceIte, hx1]
      rw [List.append_assoc]; exact qrun_climb_none j hj rest _ sibs f hLr hR' h
    · have hm' : (m == n ^^^ 1) = false := by simpa using hm
      simp only [hm', Bool.false_eq_true, ↓reduceIte] at h
      cases hc1 : climbOne n d sibs with
      | none => simp [List.cons_append, qrun, qstep, hm', hc1]
      | some p =>
        obtain ⟨x, s1⟩ := p
        rw [hc1] at h
        simp only [Option.map_eq_none_iff] at h
        have hx := climbOne_fst hc1
        have hR' : InLvl j (R ++ [x]) := by
          intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hR y hy
          · rw [hx]; omega
        have hx1 : x.1 ≠ 1 := by omega
        simp only [List.cons_append, qrun, qstep, hm', Bool.false_eq_true, ↓reduceIte, hc1,
          Option.map_some, hx1]
        have hq : (m, e) :: (rest ++ R ++ [x]) = ((m, e) :: rest) ++ (R ++ [x]) := by simp
        rw [hq]
        exact qrun_climb_none j hj ((m, e) :: rest) (R ++ [x]) s1 f hLt hR' h

theorem increasing_cons (a : Nat) (l : List Nat) :
    increasing (a :: l) = true ↔ (∀ b, l.head? = some b → a < b) ∧ increasing l = true := by
  cases l with
  | nil => simp [increasing]
  | cons b l => simp [increasing]

/-- A level's climb is the next level: its indices halved, still strictly increasing, nonempty if
the level was. -/
theorem climb_shape (j : Nat) (hj : 1 ≤ j) : ∀ (L : List Item) (sibs : List Bytes) (L' : List Item)
    (s : List Bytes), InLvl (j + 1) L → increasing (L.map (·.1)) = true → climb L sibs = some (L', s) →
    InLvl j L' ∧ increasing (L'.map (·.1)) = true ∧ L'.head?.map (·.1) = L.head?.map (·.1 / 2)
  | [], sibs, L', s, _, _, h => by
    simp only [climb, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [InLvl, increasing]
  | [(n, d)], sibs, L', s, hL, _, h => by
    simp only [climb, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, s1⟩, hc, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    have hn := hL (n, d) (by simp)
    have hx := climbOne_fst hc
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
      obtain ⟨ih1, ih2, ih3⟩ := climb_shape j hj rest sibs l s1 hLr hincr hc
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
      cases hc1 : climbOne n d sibs with
      | none => simp [hc1] at h
      | some p =>
        obtain ⟨x, s1⟩ := p
        rw [hc1] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨l, s2⟩, hc, he⟩ := h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        have hx := climbOne_fst hc1
        obtain ⟨ih1, ih2, ih3⟩ := climb_shape j hj ((m, e) :: rest) s1 l s2 hLt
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

/-- The levels: from a nonempty, strictly increasing level `j ≥ 1`, the chain ends at node `root`
with every sibling used exactly when `climbAll j` does. -/
theorem qrun_iff_climbAll : ∀ (j : Nat), 1 ≤ j → ∀ (L : List Item) (sibs : List Bytes) (root : Bytes),
    InLvl j L → L ≠ [] → increasing (L.map (·.1)) = true →
    ((∃ f, qrun f L sibs = some (root, [])) ↔
      ∃ L', climbAll j L sibs = some (L', []) ∧ (L'.headD (0, [])).2 = root)
  | 0, hj, _, _, _, _, _, _ => absurd hj (by decide)
  | 1, _, L, sibs, root, hL, hne, hinc => by
    obtain ⟨a, rest, rfl⟩ : ∃ a rest, L = a :: rest := by
      cases L with
      | nil => exact absurd rfl hne
      | cons a rest => exact ⟨a, rest, rfl⟩
    obtain ⟨n, d⟩ := a
    have hn := hL (n, d) (by simp)
    simp only [Nat.pow_one, show 2 ^ (1 + 1) = 4 from rfl] at hn
    cases rest with
    | nil =>
      have h1 : n / 2 = 1 := by omega
      simp only [climbAll, climb]
      cases hc : climbOne n d sibs with
      | none =>
        simp only [Option.map_none]
        constructor
        · rintro ⟨f, hf⟩
          cases f with
          | zero => simp [qrun] at hf
          | succ f => simp [qrun, qstep, hc] at hf
        · rintro ⟨L', hL', _⟩; simp at hL'
      | some p =>
        obtain ⟨x, s⟩ := p
        have hx := climbOne_fst hc
        simp only [Option.map_some]
        constructor
        · rintro ⟨f, hf⟩
          cases f with
          | zero => simp [qrun] at hf
          | succ f =>
            simp only [qrun, qstep, hc, Option.map_some, hx, h1, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at hf
            obtain ⟨rfl, rfl⟩ := hf
            exact ⟨[x], rfl, rfl⟩
        · rintro ⟨L', hL', hr⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hL'
          obtain ⟨rfl, rfl⟩ := hL'
          exact ⟨1, by simp [qrun, qstep, hc, hx, h1, ← hr]⟩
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
          simp only [qrun, qstep, hx, ↓reduceIte, show (2 : Nat) / 2 = 1 from rfl, Option.some.injEq,
            Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          exact ⟨[(1, hashNode d e)], by simp [climbAll, climb], rfl⟩
      · rintro ⟨L', hL', hr⟩
        simp only [climbAll, climb, hx, ↓reduceIte, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hL'
        obtain ⟨rfl, rfl⟩ := hL'
        exact ⟨1, by simp [qrun, qstep, ← hr]⟩
  | j + 2, _, L, sibs, root, hL, hne, hinc => by
    have hca : climbAll (j + 2) L sibs =
        match climb L sibs with
        | some (level, sibs) => climbAll (j + 1) level sibs
        | none => none := rfl
    rw [hca]
    cases hc : climb L sibs with
    | none =>
      simp only
      constructor
      · rintro ⟨f, hf⟩
        have := qrun_climb_none (j + 1) (by omega) L [] sibs f hL (by simp [InLvl]) hc
        simp at this; rw [this] at hf; exact absurd hf (by simp)
      · rintro ⟨_, h, _⟩; exact absurd h (by simp)
    | some p =>
      obtain ⟨L', s⟩ := p
      simp only
      obtain ⟨h1, h2, h3⟩ := climb_shape (j + 1) (by omega) L sibs L' s hL hinc hc
      have hne' : L' ≠ [] := by
        intro h0; rw [h0] at h3
        cases L with
        | nil => exact hne rfl
        | cons a l => simp at h3
      have hrun := fun f => qrun_climb (j + 1) (by omega) L [] sibs L' s f hL (by simp [InLvl]) hc
      simp only [List.append_nil, List.nil_append] at hrun
      rw [← qrun_iff_climbAll (j + 1) (by omega) L' s root h1 hne' h2]
      constructor
      · rintro ⟨f, hf⟩
        exact ⟨f, by rw [← hrun]; exact qrun_mono f _ _ _ _ hf⟩
      · rintro ⟨f, hf⟩
        exact ⟨f + L'.length, by rw [hrun]; exact hf⟩

theorem increasing_map_add (c : Nat) : ∀ (l : List Nat), increasing l = true → increasing (l.map (c + ·)) = true
  | [], _ => by simp [increasing]
  | [_], _ => by simp [increasing]
  | a :: b :: l, h => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, increasing, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by simpa using increasing_map_add c (b :: l) h.2⟩

/-- **The climb chain accepts exactly what the model's multi-opening accepts.** On leaves that
are nonempty, strictly increasing and below `2^h` (what the transcript's list and the later stages'
derived lists are), the chain of climb lanes reaches a node of index `1` equal to `root` with every
sibling used iff `rootFromOpening h leaves sibs = some root`. -/
theorem qrun_iff_rootFromOpening (h : Nat) (h0 : 0 < h) (h64 : h < 64) (leaves : List Item)
    (sibs : List Bytes) (root : Bytes) (hne : leaves ≠ []) (hinc : increasing (leaves.map (·.1)) = true)
    (hlt : ∀ x ∈ leaves, x.1 < 2 ^ h) :
    (∃ f, qrun f (leaves.map fun (i, d) => (2 ^ h + i, d)) sibs = some (root, [])) ↔
      rootFromOpening h leaves sibs = some root := by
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
  rw [qrun_iff_climbAll h h0 _ sibs root hL hne' hinc']
  have hemp : leaves.isEmpty = false := by simpa using hne
  simp only [rootFromOpening, hemp, hinc, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    show h ≠ 0 by omega, show ¬ 64 ≤ h by omega, hlast, ne_eq, not_true_eq_false, or_self]
  constructor
  · rintro ⟨L', hc, hr⟩; rw [hc]; cases L' <;> simp_all
  · intro hc
    split at hc
    · rename_i level hl; exact ⟨level, hl, by simpa using hc⟩
    · exact absurd hc (by simp)

/-- Satisfiable: one leaf at height `1` with its sibling. -/
theorem qrun_satisfiable (d s : Bytes) :
    qrun 1 ([(0, d)].map fun (i, d) => (2 ^ 1 + i, d)) [s] = some (hashNode d s, []) ∧
      rootFromOpening 1 [(0, d)] [s] = some (hashNode d s) := by
  constructor
  · simp [qrun, qstep, climbOne]
  · simp [rootFromOpening, increasing, climbAll, climb, climbOne]

/-- The tooth: without strict increase the chain accepts two copies of one leaf, which the model
refuses. -/
theorem tooth_qrun_needs_increasing (d e s : Bytes) :
    qrun 1 ([(0, d), (0, e)].map fun (i, d) => (2 ^ 1 + i, d)) [s] = some (hashNode d s, []) ∧
      rootFromOpening 1 [(0, d), (0, e)] [s] = none := by
  constructor
  · simp [qrun, qstep, climbOne]
  · simp [rootFromOpening, increasing]

#assert_std_axioms qrun_iff_rootFromOpening qrun_satisfiable tooth_qrun_needs_increasing

/-! ## 7. What the program checks is `verify`

The entry and its regions check, for the row the program is compiled for: the transcript's
challenges (`coins`) and grinding word, the counts, the nonce, the column checks, the sum-check's
end, and the query phase. `verify_ok_iff`: `verify` accepts exactly when all of those hold, so a
run that makes each check as the model states it accepts exactly the proofs `verify` accepts at
the statement it exposes (`stmtDigest root claims`). That each compiled region computes the model's
function it checks (`txSrc` the coins, a climb lane `qstep`, a leaf lane `fill`, the leaf hash and
`foldFiber`, `fcwSrc` `finalCodeword`, `fieldSrc` `colsOk` and `sumcheckOk`, `stmtWords`
`stmtDigest`) is a statement about the regions' `evalSrc`, not proved here; the known-answer tests
run it. -/

open Dsig.Spine.BinPcsVerify (verify claimsBad shapeBad colsOk sumcheckOk coins queryPhase Proof
  Transcript totalFolds E) in
theorem verify_ok_iff (r : Row) (root : Bytes) (claims : List (List E × E)) (pf : Proof)
    (t : Transcript) :
    verify r root claims pf t = .ok () ↔
      claimsBad r claims = false ∧ shapeBad r claims pf = false ∧ colsOk claims pf = true ∧
      sumcheckOk r claims pf (coins r root claims pf t) = true ∧
      (coins r root claims pf t).powWord % 2 ^ r.powBits = 0 ∧ ¬(r.powBits = 0 ∧ pf.nonce ≠ 0) ∧
      queryPhase r root pf ((coins r root claims pf t).rs.take (totalFolds r)) pf.final
        (coins r root claims pf t).qIdx = .ok () := by
  unfold verify
  by_cases h1 : claimsBad r claims <;> simp only [h1] <;> try simp
  by_cases h2 : shapeBad r claims pf <;> simp only [h2] <;> try simp
  by_cases h3 : colsOk claims pf <;> simp only [h3] <;> try simp
  by_cases h4 : sumcheckOk r claims pf (coins r root claims pf t) <;> simp [h4]
  by_cases h5 : (coins r root claims pf t).powWord % 2 ^ r.powBits = 0 <;> simp [h5]
  by_cases h6 : r.powBits = 0 ∧ pf.nonce ≠ 0
  · simp [h6]
  · have h6' : r.powBits = 0 → pf.nonce = 0 := fun h =>
      Classical.byContradiction fun hn => h6 ⟨h, hn⟩
    rw [if_neg h6]
    exact ⟨fun h => ⟨h6', h⟩, fun h => h.2⟩

#assert_std_axioms verify_ok_iff

/-! ## 8. Artifacts -/

/-- The query phase's plan: the header cell, `pow_bits`, the stage count, then per stage
`(k, h, rootPos)`. -/
def encodeQpPlan (ar : TxArena) (powBits : Nat) (sts : List QpStage) : ByteArray :=
  let ba := [qpHdr ar, powBits, sts.length].foldl (fun ba x => pushU64 ba (BitVec.ofNat 64 x)) ByteArray.empty
  sts.foldl (fun ba st => [st.k, st.h, st.rootPos].foldl (fun ba x => pushU64 ba (BitVec.ofNat 64 x)) ba) ba

def emitQpArtifacts (outDir : String) (only : List String := []) : IO Unit := do
  IO.FS.createDirAll outDir
  for (name, bits, t, nc) in txShapes.filter fun (n, _) => only.isEmpty || only.contains n do
    match shippedRow bits t with
    | none => throw (IO.userError s!"no row {name}")
    | some r =>
      let p := txPlan r (lbl s!"binpcs-kat/{name}") nc
      let sts := qpStages r p
      let book := vpBook s!"vp_{name}" r p
      IO.FS.writeBinFile s!"{outDir}/vp_{name}.sembook" (encodeSemBook book)
      IO.FS.writeBinFile s!"{outDir}/vp_{name}.qpplan" (encodeQpPlan p.arena r.powBits sts)
      if name == "c13" then
        for (tag, ck) in [("noleaf", ({ leaf := false, fold := false } : QpChecks)), ("noclimb", { climb := false }),
            ("nocount", { count := false }), ("nosib", { sib := false }), ("nononce", { nonce := false }),
            ("nofcw", { fcw := false }), ("noquery", { query := false }),
            ("noquery_nofield", { query := false, cols := false, sumcheck := false })] do
          IO.FS.writeBinFile s!"{outDir}/vp_{name}_{tag}.sembook" (encodeSemBook (vpBook s!"vp_{name}_{tag}" r p ck))
      if name == "c17" then
        IO.FS.writeBinFile s!"{outDir}/vp_{name}_nocount.sembook" (encodeSemBook (vpBook s!"vp_{name}_nocount" r p { count := false }))
      if name == "offcode0" then
        IO.FS.writeBinFile s!"{outDir}/vp_{name}_nofold.sembook" (encodeSemBook (vpBook s!"vp_{name}_nofold" r p { fold := false }))
      IO.println s!"VP {name}: stages {repr sts}, powBits {r.powBits}, hdr {qpHdr p.arena}"
      for rg in book.regions.drop 3 do
        IO.println s!"  region {rg.src.name}: words={rg.circuit.numWords}, andRows={rg.circuit.andRows.length}, effects={rg.effects.length}"

end PanZk.Zkvm.SemVmQueryPhase
