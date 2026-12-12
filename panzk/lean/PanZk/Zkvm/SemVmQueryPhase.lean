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
* **Final codeword** (regions `3 + 2 S` and `4 + 2 S`): `finalCodeword` of the absorbed final
  polynomial as two chains of butterfly lanes (the values between them advice, each checked by the
  lane that computes it), the second checked against the arena's table the last stage's leaf lanes
  read.
* **Field checks** (regions `5 + 2 S ..`): `colsOk` and the combined lanes (a lane per claim),
  `wEvalOf` (a lane per claim and eight Frobenius indices), `frobCoeffs`' tables (one lane),
  `sigmaOf` (a lane per limb), `finalEvalOf` (a lane per 64 coefficients), and the claim chain with
  `sumcheckOk` (one lane); section 4.
* **Statement**: the entry returns, in the `ArenaHashPtr` mode, the cell of `stmtDigest pre root
  claims`, computed from the absorbed root and claims; for an opening inside a longer transcript
  (`TxStart.resume`), `pre` is the sponge the transcript starts from, so it is part of the statement
  (the rest of a `sem_vm` verifier produces it).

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
* the codeword table: checked entry by entry by the codeword's second chain;
* the advice of the field half (the values between the codeword's chains, the combined lanes'
  prefixes, `frobCoeffs`' tables, the claims' `W` terms, `sigma`, `P_low~(r_tail)`), at constant
  offsets from `pFC`: each entry checked equal to what the one lane that computes it computes, and
  read only by later lanes;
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
  /-- The arena's codeword table is the final polynomial's codeword (the second chain). -/
  fcw : Bool := true
  /-- The values between the codeword's two chains are the first chain's. -/
  fci : Bool := true
  /-- The combined lanes' prefix tables are the claims'. -/
  comb : Bool := true
  /-- `frobCoeffs`' tables are `alpha`'s. -/
  frob : Bool := true
  /-- The claims' `W` terms are their chains' sums. -/
  wsum : Bool := true
  /-- `sig` is `sigmaOf`. -/
  sig : Bool := true
  /-- `fe` is `finalEvalOf`. -/
  fe : Bool := true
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

/-- The codeword's layers (`vars = finalVars + 1`), its coset bits (`r = logInvRate - 1`), and the
split of the layers between the two chains: `A` layers in the first, `B` in the second. -/
def FcShape.vars (fs : FcShape) : Nat := fs.fv + 1
def FcShape.cb (fs : FcShape) : Nat := fs.lir - 1
def FcShape.la (fs : FcShape) : Nat := fs.vars / 2
def FcShape.lb (fs : FcShape) : Nat := fs.vars - fs.la

/-- Where the advice past the codeword table is, in cells from `pFC` (`nfc` the codeword's
length, `K` the claims): the codeword after the first chain's layers (`i1`), the claims' combined
lanes, one table per prefix of the claims (`comb`), `frobCoeffs`' tables (`sTab`, 64 values, and
`tTab`, `tTab[j mod 5]` for `j < 12`), the claims' `W` terms (`w`), `sigma` and `P_low~(r_tail)`
(`fe`), five words in three cells each. -/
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

/-- `base + 3 i` (cells of five-word values). -/
def idx3 (base i : Nat) : SP Nat := do
  let i2 ← SP.shl i 1
  let i3 ← SP.add i2 i
  SP.add base i3

def addC (x k : Nat) : SP Nat := if k = 0 then pure x else SP.addK x (BitVec.ofNat 64 k)

/-- The field value of the five words at cell `c`, read under `en` (zero when disabled). -/
def readVal (en c : Nat) : SP Nat := do
  let ws ← readCells en c 3
  SP.extFromWords (ws.take 5)

/-- A mask, set when the five words at cell `c` (read under `en`) are not the field value `f`. -/
def valBad (en c f : Nat) : SP Nat := do
  let ws ← readCells en c 3
  let fw ← SP.extToWords f
  neqWords (ws.take 5) fw

/-- Bit `i` of the word `x` as a field value (`0` or `1`). -/
def bitE (x i : Nat) : SP Nat := do
  let z ← SP.const 0#64
  let one ← SP.const 1#64
  let s ← if i = 0 then pure x else SP.shr x i.toUInt8
  let b ← SP.and s one
  SP.extFromWords [b, z, z, z, z]

/-- The `n + 1` stream words from word `wa` on (`wa` a value), read under `en`: the cells from
`wa / 2`, the first word dropped when `wa` is odd. -/
def rawWords (en wa n : Nat) (par : Option Nat := none) : SP (List Nat) := do
  let z ← SP.const 0#64
  let ca ← SP.shr wa 1
  let ws ← readCells en ca ((n + 3) / 2)
  match par with
  | some p => return (ws.drop p).take (n + 1)
  | none => (List.range (n + 1)).mapM fun i => SP.mux wa (ws.getD (i + 1) z) (ws.getD i z)

/-- The `n` words from byte `o` (a constant below 8) of the words `w`. -/
def shiftWords (w : List Nat) (o n : Nat) : SP (List Nat) := do
  let z ← SP.const 0#64
  (List.range n).mapM fun i => do
    if o = 0 then pure (w.getD i z) else
      let a ← SP.shr (w.getD i z) (8 * o).toUInt8
      let b ← SP.shl (w.getD (i + 1) z) (64 - 8 * o).toUInt8
      SP.xor a b

/-- The `n` little-endian stream words from byte `pb` on (`pb` a value), read under `en`; `os` are
the values `pb % 8` can take (constants). -/
def streamAt (en pb n : Nat) (os : List Nat) : SP (List Nat) := do
  let wa ← SP.shr pb 3
  let w ← rawWords en wa n
  match os with
  | [o] => shiftWords w o n
  | _ =>
    let z ← SP.const 0#64
    let seven ← SP.const 7#64
    let ob ← SP.and pb seven
    let mut out : List Nat := List.replicate n z
    for o in os do
      let v ← shiftWords w o n
      let oc ← SP.const (BitVec.ofNat 64 o)
      let hit ← SP.eq ob oc
      out ← (List.range n).mapM fun i => SP.mux hit (v.getD i z) (out.getD i z)
    return out

/-- `lo = a + tw o`, `hi = lo + o` with `tw = c + y` (`c` a constant, `y` a field value or none). -/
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

/-- The lane-dependent part of a twiddle: `Σ_i bits_i T[pos_i]` over field values of bits, or none
when every coefficient is zero. -/
def twLin (basis : List GF2_64) (bits : List (Nat × Nat)) : SP (Option Nat) := do
  let ts := bits.filterMap fun (b, pos) =>
    let c := basis.getD pos (GF2_64.ofNat 0)
    if c.val = 0 then none else some (b, 0, gfE c)
  if ts.isEmpty then return none
  let y ← SP.extLinC 0 ts
  return some y

/-! ### The final codeword as two chains

`finalCodeword` is `vars = finalVars + 1` layers of butterflies on `2^dF` values. Layer `L` pairs
the values that differ in bit `r + L` of the original index (`r = logInvRate - 1`, the coset bits
`b_0 .. b_(r-1)` never paired) and produces a new bit `t_L`; its twiddle is
`twiddle(totalFolds + vars - 1 - L, j)` with `j = Σ_(k<L) t_k 2^(L-1-k) + Σ_(c<r) b_c 2^(L+c)`,
`GF(2)`-linear in `j`'s bits. The first chain runs layers `0 .. A - 1`, a lane per coset and value
of the bits not yet paired; the second runs layers `A .. vars - 1`, a lane per coset and value of
`t_0 .. t_(A-1)`. In a lane the twiddle is a constant plus a linear form over the lane's bits. The
values between the chains are advice (`i1`), each checked by the first chain's lane that computes
it and read by the second's. -/

/-- The first chain's lane `λ = β 2^B + G` (region `rid`, `λ = arg0` of `arg1`, carried `pFC`):
the coefficients `c = bitRev(ℓ, A) 2^B + G` for `ℓ < 2^A` (zero past the `2^finalVars + 1`), layers
`0 .. A - 1`, and output `ℓ = Σ_k t_k 2^k` checked against `i1[(β 2^A + bitRev(ℓ, A)) 2^B + G]`. -/
def fcaSrc (rid : Nat) (tws : Array (List GF2_64)) (fs : FcShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
    SP.regionC rid "binpcs_fc_a" 1 1 do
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
  let w0 := fs.finPos / 8
  let o := fs.finPos % 8
  let mut cur : Array Nat := Array.replicate (2 ^ A) 0
  let zeroE ← SP.extConst 0
  for l in List.range (2 ^ A) do
    let rl := Dsig.Spine.BinPcsVerify.bitRev l A
    if l % 2 = 0 then
      let wa ← addC g5 (w0 + 5 * rl * 2 ^ B)
      let ws ← rawWords one wa 5
      let v ← shiftWords ws o 5
      let x ← SP.extFromWords v
      cur := cur.set! l x
    else if l = 1 then
      let wc ← SP.const (BitVec.ofNat 64 (w0 + 5 * 2 ^ fs.fv))
      let ws ← rawWords gz wc 5
      let v ← shiftWords ws o 5
      let x ← SP.extFromWords v
      cur := cur.set! l x
    else
      cur := cur.set! l zeroE
  for L in List.range A do
    let step := fs.tf + (vars - 1 - L)
    let basis := tws.getD step []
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

/-- The second chain's lane `μ = β 2^A + τ''` (`t_k` bit `A - 1 - k` of `μ`; `arg0` of `arg1`,
carried `pFC`): the `2^B` values `i1[μ 2^B + bitRev(m, B)]`, layers `A .. vars - 1`, and output `m`
checked against the codeword table's entry `μ 2^B + bitRev(m, B)`. -/
def fcbSrc (rid : Nat) (tws : Array (List GF2_64)) (fs : FcShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
    SP.regionC rid "binpcs_fc_b" 1 1 do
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
    let basis := tws.getD step []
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

/-! ## 4. The rest of `verify`'s field checks

`colsOk`, `sigmaOf`, the sum-check's claim chain (`claimGo`), `finalEvalOf`, `wEvalOf` and
`sumcheckOk`, on the words the transcript absorbed (the claims, the lanes, the round messages, the
fold terms, the final polynomial) and the challenges it squeezed (`eta`, `alpha`, the fold rounds'
`(alpha_j, beta_j)`, the tail rounds' `r_j`), at stream offsets that are constants or, for claim
`i`, a constant plus `i` times the claims' stride. Repeated work is a chain's lanes:

* **Claims** (a lane per claim): the column check, the combined lanes' prefix
  `C_i = C_(i-1) + eta^i lanes_i` checked against its table, and the call that starts the claim's
  `W` chain.
* **`W`** (a lane per claim and eight Frobenius indices `i'`): the running sum of
  `tTab[i' mod 5] sTab[i' mod 64] w^(2^i') Π_t (1 + r'_t + z_t^(2^i'))`, `z_t^(2^i')` and
  `w^(2^i')` carried, squared from lane to lane; the claim's last lane checks the sum against `w[i]`.
* **`frobCoeffs`** (one lane): the powers of `alpha` and the tables `sTab`, `tTab` (constant
  coefficients), checked against theirs.
* **`sigma`** (a lane per limb `l`, from `4` down): bit `b` of limb `l` of the 64 combined lanes is
  row `64 l + b` (a bit transpose), `H_l = Σ_b alpha^b row_(64l+b)` by Horner, and
  `acc = acc alpha^64 + H_l` carried; the last lane checks `acc` against `sig`.
* **`P_low~(r_tail)`** (a lane per 16 coefficients): `Σ_c fin_c Π_(t ∈ c) r_t` over the lane's
  block, times the block's monomial, summed; the last lane checks it against `fe`.
* **The end** (one lane): the claim chain from `sig`, and `claim = fe Σ_i w[i]`. -/

/-- Where `verify`'s field inputs are in the stream: the claims' first point, value and lanes
(byte offsets) and their strides, the residues mod 8 those offsets take, and the rest at constant
offsets. -/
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

/-- A claim's point stride (`binpcs/point` and `binpcs/value` absorbs) and lanes stride. -/
def FdShape.pStride (fd : FdShape) : Nat := 96 + 40 * fd.bitVars
def FdShape.lStride (_ : FdShape) : Nat := 28 + 64 * 40
def residues (xs : List Nat) : List Nat := (xs.map (· % 8)).eraseDups
/-- The stream offset of `r'_t` (a fold round's `alpha_j`, a tail round's `r_j`). -/
def FdShape.rp (fd : FdShape) (t : Nat) : Nat :=
  if t < fd.tf then fd.as.getD t 0 else fd.rs.getD (t - fd.tf) 0
/-- The final evaluation's lanes: `2^m` coefficients each (the word address of a lane's first is
`finPos / 8 + 5 · 2^m β`, of one parity). -/
def FdShape.fm (fd : FdShape) : Nat := min fd.fv 4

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

/-- **A claim** (region `rid`, lane `i = arg0` of `K = arg1`; carried the claim's point and lanes
byte offsets, `eta^i`'s five words and `pFC`): `laneDot(z[..6], lanes) = v`; the prefix
`C_i[u] = C_(i-1)[u] + eta^i lanes_i[u]` (`C_(-1) = 0`) checked against its table; the call that
starts the claim's `W` chain (region `wId`) with `z[6..]`, `eta^i`, a zero sum and `i' mod 5 = 0`. -/
def colsSrc (rid wId : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
    SP.regionC rid "binpcs_claims" 1 8 do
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
  let zw ← streamAt one pP (5 * fd.bitVars) (residues fd.points)
  let zs ← (List.range fd.bitVars).mapM fun t => SP.extFromWords ((zw.drop (5 * t)).take 5)
  let pV ← addC pP (fd.values.headD 0 - fd.points.headD 0)
  let vw ← streamAt one pV 5 (residues fd.values)
  let v ← SP.extFromWords vw
  let lw ← streamAt one pL 320 (residues fd.lanes)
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

/-- The Frobenius indices per `W` lane. -/
def wPer : Nat := 8

/-- **`W`** (region `rid`, lane `i' = arg0` (a multiple of `wPer`) of claim `i = arg1`; carried
`z_t^(2^i')` for `t < wordVars`, `w^(2^i')`, the running sum, `i' mod 5` and `pFC`): for
`i' .. i' + wPer - 1` the terms `tTab[i' mod 5] sTab[i' mod 64] w^(2^i') Π_t (1 + r'_t + z_t^(2^i'))`
added to the sum (the squarings inside a lane are Frobenius terms); the next lane gets the
carried values squared `wPer` times, or the claim's last lane checks the sum against `w[i]`. -/
def wSrc (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
    SP.regionC rid "binpcs_wsum" 1 (5 * fd.wv + 12) do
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

/-- **`frobCoeffs`** (region `rid`, one lane, `pFC = arg0`): `alpha^u` for `u < 64` (62 products;
`alpha^64`, `alpha^128`, `alpha^256` are Frobenius terms), `sTab`, `tTab`, checked against the
tables `sTab` and `tTab[j mod 5]`, `j < 12`. -/
def frobSrc (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
    SP.regionC rid "binpcs_frob" 1 0 do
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

/-- **`sigma`** (region `rid`, lane `l = arg0` from `4` down; carried the sum and `pFC`): limb `l`
of the 64 combined lanes (the last prefix table), transposed to rows `64 l + b`,
`H_l = Σ_b alpha^b row_(64l+b)` by Horner, `acc = acc alpha^64 + H_l`; lane `0` checks `acc`
against `sig`. -/
def sigSrc (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
    SP.regionC rid "binpcs_sigma" 1 6 do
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

/-- **`P_low~(r_tail)`** (region `rid`, lane `β = arg0` of `arg1`; carried the sum and `pFC`):
the block's `2^m` coefficients (`m = fm`), `Σ_c fin_(β 2^m + c) Π_(t < m, c_t = 1) r_t` (fold
variable `0` first), times `Π_(t ≥ m, β_(t-m) = 1) r_t`, added to the sum; the last lane checks it
against `fe`. -/
def feSrc (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
    SP.regionC rid "binpcs_final_eval" 1 6 do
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
  let wa ← addC s5 (fd.finPos / 8)
  let raw ← rawWords one wa (5 * 2 ^ m) (some (fd.finPos / 8 % 2))
  let fw ← shiftWords raw (fd.finPos % 8) (5 * 2 ^ m)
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

/-- **The end** (region `rid`, one lane, `pFC = arg0`): the claim chain from `sig` (a fold round
`c0 + (c + c2 + c2 a) a + b (e0 + e1 a)`, a tail round without the `b` term), and the sum-check's
end `claim = fe Σ_i w[i]`. -/
def finSrc (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SemSrc :=
    SP.regionC rid "binpcs_sumcheck_end" 1 0 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let pFC ← SP.arg0
  let sc ← addC pFC la.sig
  let sig ← readVal one sc
  let mut c := sig
  for i in List.range fd.wv do
    let c0 ← streamExt one (fd.sc.getD i 0)
    let c2 ← streamExt one (fd.sc.getD i 0 + 40)
    let a ← streamExt one (fd.rp i)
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

/-! ## 5. The statement, and the entry

The program's statement is the commitment root and the claims: the entry returns, in the
`ArenaHashPtr` mode, the cells `dC, dC + 1` holding `stmtDigest pre root claims`, the TurboSHAKE256
digest (domain `0x2E`, 32 bytes) of `pre`, the root (its 50 bytes and six zeros) and per claim its
point's and value's bytes, computed from the stream's words, the words the transcript absorbed.
`pre` is empty for a fresh transcript and the starting sponge's 25 words (200 bytes) for a resumed
one: the words at cells `spCell ..`, which the transcript chain starts from. The row, the protocol
label (or the resume position) and the claim count are the program's constants. -/

def stmtDomain : UInt8 := 0x2E

/-- The bytes the statement digest hashes. -/
def stmtBytes (pre root : Bytes) (claims : List (List Dsig.Spine.BinPcsVerify.E × Dsig.Spine.BinPcsVerify.E)) :
    Bytes :=
  pre ++ root ++ List.replicate 6 0 ++
    claims.flatMap fun cl => Dsig.Spine.BinPcsVerify.extsBytes cl.1 ++ Dsig.Spine.BinPcsVerify.extBytes cl.2

/-- The statement digest: what an accepting run exposes as its root. -/
def stmtDigest (pre root : Bytes) (claims : List (List Dsig.Spine.BinPcsVerify.E × Dsig.Spine.BinPcsVerify.E)) :
    Bytes :=
  Dsig.Emit.turboShake256List (stmtBytes pre root claims) stmtDomain 32

/-- The statement digest's cell: the even cell after the header and the nonce cell. -/
def stmtCell (ar : TxArena) (nStages : Nat) : Nat := (qpHdr ar + 4 * nStages + 2) / 2 * 2

/-- A resumed transcript's sponge: 25 words from the cell after the statement digest's two. -/
def spCell (ar : TxArena) (nStages : Nat) : Nat := stmtCell ar nStages + 2

/-- The statement digest's four words, computed from the starting sponge's words `sp` (none for a
fresh transcript) and the stream (`rootPos` the root's offset). -/
def stmtWords (fd : FdShape) (rootPos : Nat) (sp : List Nat) : SP (List Nat) := do
  let one ← SP.const 1#64
  let root ← streamDigest one rootPos
  let mut m := sp ++ root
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
def qpEntry (ar : TxArena) (sts : List QpStage) (fs : FcShape) (fd : FdShape) (powBits : Nat) (ck : QpChecks)
    (sp : List Nat) (kk : Nat) (_r : Nat) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let hdr := qpHdr ar
  let dc ← SP.const (BitVec.ofNat 64 (stmtCell ar sts.length))
  let dw ← readCells one dc 2
  let sw ← stmtWords fd ((sts.headD ⟨0, 0, 0, 0, []⟩).rootPos) sp
  let badD ← neqWords dw sw
  let nc ← SP.const (BitVec.ofNat 64 (hdr + 4 * sts.length))
  let (nonce, pFC) ← SP.consRead one nc
  let qOn ← SP.const (if ck.query then 1#64 else 0#64)
  let rb := 3 + 2 * sts.length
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
def vpBook (name : String) (r : Row) (p : TxPlan) (ck : QpChecks := {}) : SemBook :=
  let sts := qpStages r p
  let tws := Dsig.Spine.BinPcsVerify.twBases r.shape.d0 (r.shape.wordVars + 1)
  let n := sts.length
  let fs := fcShape r p
  let fd := fdShape r p
  let la : AdvLay := ⟨2 ^ (fs.fv + fs.lir), fd.K⟩
  let rb := 3 + 2 * n
  { name, hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := [txEntrySrc p.lanes.length p.arena p.nq (if p.resume then some (spCell p.arena n) else none)
          (qpEntry p.arena sts fs fd r.powBits ck),
        txSrc p.lanes.length p.table, qSrc p.arena p.nq] ++
      ((sts.zip (List.range n)).flatMap fun (st, s) =>
        [if s = 0 then leaf0Src p.arena tws st (n = 1) ck else leafSrc (3 + 2 * s) tws st (s + 1 = n) ck,
          climbSrc (4 + 2 * s) st ck]) ++
      [fcaSrc rb tws fs la ck, fcbSrc (rb + 1) tws fs la ck, colsSrc (rb + 2) (rb + 3) fd la ck,
        wSrc (rb + 3) fd la ck, frobSrc (rb + 4) fd la ck, sigSrc (rb + 5) fd la ck, feSrc (rb + 6) fd la ck,
        finSrc (rb + 7) fd la ck] }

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
the statement it exposes (`stmtDigest pre root claims`). That each compiled region computes the model's
function it checks (`txSrc` the coins, a climb lane `qstep`, a leaf lane `fill`, the leaf hash and
`foldFiber`, the codeword's two chains `finalCodeword`, the claims', `W`, `frobCoeffs`, `sigma`,
final-evaluation and end regions `colsOk` and `sumcheckOk`, `stmtWords` `stmtDigest`) is a statement about the regions' `evalSrc`, not proved here; the known-answer tests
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

/-- Every check of the field half off (the forged advice tests' book). -/
def noAdvice : QpChecks :=
  { fold := false, fcw := false, fci := false, comb := false, frob := false, wsum := false, sig := false,
    fe := false, cols := false, sumcheck := false }

/-- The verifier program's shapes: the known-answer shapes on fresh transcripts; `c27`, the
`2^27`-bit row (its opening is generated by the Rust test at run time); `t13`, the opening inside
the `sem_vm` proof of the recursive-tree book at depth 13 (a `2^27`-bit table, one claim after the
claim batch), whose transcript resumes at byte 112 of the rate (`tree_opening` in the Rust test
checks that position; it is the length of everything that proof's verifier absorbs before the
opening, modulo the rate, so it moves whenever a coprocessor's messages or the statement do).

The position is a constant of the book and not an input, because the whole layout is compiled
against it: which lanes absorb and which refill, each lane's template and the arena's cells
(`SemVmTranscript.txPlan`). The statement binds it all the same: a `sem_vm` statement names the
program by its book's digest (`SemVmBookDigest.bookDigest`), the templates are in the book, and a
program compiled for one position refuses an opening that starts at another (the Rust test
`verifier_program_refuses_an_opening_at_another_position`). A program that verifies a whole proof
starts from a fresh transcript and has no such constant. -/
def vpShapes : List (String × Nat × Dsig.ConcreteSecurity.BinPcsPlan.Target × Nat × TxStart) :=
  txShapes.map (fun (n, b, t, c) => (n, b, t, c, .fresh (lbl s!"binpcs-kat/{n}"))) ++
    [("c27", 27, .classical128, 1, .fresh (lbl "binpcs-kat/c27")), ("t13", 27, .classical128, 1, .resume 112)]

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
      IO.FS.writeBinFile s!"{outDir}/vp_{name}.qpplan" (encodeQpPlan p.arena r.powBits sts)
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
      IO.println s!"VP {name}: stages {repr sts}, powBits {r.powBits}, hdr {qpHdr p.arena}"
      for rg in book.regions.drop 3 do
        IO.println s!"  region {rg.src.name}: words={rg.circuit.numWords}, andRows={rg.circuit.andRows.length}, effects={rg.effects.length}, slots={rg.nslot}, fieldRows={rg.bx.length}"

end PanZk.Zkvm.SemVmQueryPhase
