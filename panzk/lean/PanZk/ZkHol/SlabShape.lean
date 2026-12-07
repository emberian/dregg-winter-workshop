import PanZk.ZkHol.Soundness
import PanZk.ZkHol.SlabChk

/-!
# The zkHOL checker as a `SlabCircuit`: shape, word layout, checks, decoding

`zkHolSlabCircuit sh` is the circuit of the proof-DAG checker `checkDag` for one public *shape*
`sh`. The shape is the public statement: the name and string tables, the public terms (axioms
and target, `ZkHolShape.pub`), the table capacities, and a structured tape with the tag of every
arena row, the kind, source tag and branch of every memo row, and the rule of every step. All
handles, pointers, names, types and memo results stay in the private word trace.

## Word layout

| region | words | contents |
|--------|-------|----------|
| `oNode` | `2 · 2^arenaLogK` | arena rows `tag | rng << 8 | a << 32`, `b | c << 32`; padding tag `255` |
| `oMemo` | `4 · 2^memoLogK` | memo rows `kind | cut << 32`, `src | env << 32`, `dst | m1 << 32`, `m2 | m3 << 32`; padding kind `255` |
| `oStep` | `2^stepLogK` | step sequents `hyps | concl << 32` |
| `oSort` | `4 · 2^arenaLogK` | the arena rows sorted by `(word0, word1)`, each with its row index |
| `oArx` | one per arena row | `binder memo row | sorted position << 32` |
| `oStx` | four per step | `p0 | p1 << 32`, `aux | o1 << 32`, `o2 | o3 << 32`, `o4` |
| `oEnv` | one per environment entry | `key | value << 32`, type environments first |
| `oEmb` | one per public row | the arena handle of the public row |
| `oBlkA` … | per block | lookup results of each block's checks, `blockNeed` words per block |
| `oAux` | `Chk.auxN` per check | auxiliary words of the compiled checks |

A block (one arena row, environment entry, memo row, step or public row) takes exactly the words
its checks read into: `blockNeed` of the block's checks generated at offset `0`. Blocks follow
one another (`blkA`, `blkM`, `blkS`), so a block's size depends on its tag, kind or rule, not on
the largest one.

The tables are: `0` arena (2 words per entry), `1` memo (4), `2` steps (1), `3` the public tag
class table (16 entries, 2 words), `4` the sorted arena (4).
-/

namespace PanZk.ZkHol.Slab

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-! ## The shape -/

/-- Public tape of one memo row: kind, tag of its source row, branch, environment index and
environment position (`0` absent, `i + 1` entry `i`). -/
structure MemoT where
  kind : Nat
  stag : Nat
  br : Nat
  env : Nat
  found : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A field of a public row: a literal (name, string, de Bruijn index) or an earlier public row. -/
inductive PubField where
  | lit (n : Nat)
  | row (i : Nat)
  deriving DecidableEq, Repr, Inhabited

def PubField.n : PubField → Nat
  | .lit n => n
  | .row i => i

structure PubRow where
  tag : Nat
  a : PubField
  b : PubField
  c : PubField
  deriving DecidableEq, Repr, Inhabited

structure ZkHolShape where
  names : List OTName
  strs : List String
  arenaLogK : Nat
  memoLogK : Nat
  stepLogK : Nat
  /-- `(tag, branch)` of each arena row. -/
  rows : List (Nat × Nat)
  memo : List MemoT
  /-- `(rule, axiom index)` of each step. -/
  steps : List (Nat × Nat)
  tyEnvLens : List Nat
  fvEnvLens : List Nat
  pub : List PubRow
  /-- Each axiom as `(hypothesis list, conclusion)` public rows. -/
  axioms : List (Nat × Nat)
  /-- `(step, hypothesis list, conclusion)`: the exported step and its public sequent. -/
  target : Nat × Nat × Nat
  deriving Repr, Inhabited

section Layout
variable (sh : ZkHolShape)

def nN : Nat := sh.rows.length
def nM : Nat := sh.memo.length
def nS : Nat := sh.steps.length
def nP : Nat := sh.pub.length
def nTyE : Nat := sh.tyEnvLens.sum
def nFvE : Nat := sh.fvEnvLens.sum
def NK : Nat := 2 ^ sh.arenaLogK
def MK : Nat := 2 ^ sh.memoLogK
def SK : Nat := 2 ^ sh.stepLogK

def oNode (_sh : ZkHolShape) : Nat := 0
def oMemo : Nat := 2 * NK sh
def oStep : Nat := oMemo sh + 4 * MK sh
def oSort : Nat := oStep sh + SK sh
def oArx : Nat := oSort sh + 4 * NK sh
def oStx : Nat := oArx sh + nN sh
def oEnv : Nat := oStx sh + 4 * nS sh
def oEmb : Nat := oEnv sh + nTyE sh + nFvE sh
def oBlkA : Nat := oEmb sh + nP sh

/-- Global index of entry `i` of type environment `e`. -/
def tyG (e i : Nat) : Nat := (sh.tyEnvLens.take e).sum + i
/-- Global index of entry `i` of term environment `e`. -/
def fvG (e i : Nat) : Nat := nTyE sh + (sh.fvEnvLens.take e).sum + i

end Layout

/-! ## Tables -/

def T_NODE : Nat := 0
def T_MEMO : Nat := 1
def T_STEP : Nat := 2
def T_CLASS : Nat := 3
def T_SORT : Nat := 4

/-- Class bits of a tag: bit 0 type, bit 1 term, bit 2 hypothesis list. -/
def classBits (t : Nat) : Nat :=
  if t ≤ 3 then 1 else if t ≤ 8 then 2 else if t ≤ 10 then 4 else 0

/-- Entry `t` of the class table: the class bits, and an all-ones mask when a term row keeps its
type in field `c` (application, abstraction) rather than `b`. -/
def classRow (t : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 (classBits t), if t = 7 ∨ t = 8 then BitVec.allOnes 64 else 0#64]

def classRows : List (List (BitVec 64)) := (List.range 16).map classRow

def tablesOf (sh : ZkHolShape) : List ShoutTableDecl :=
  [ ⟨sh.arenaLogK, 2, .witnessSlice (oNode sh)⟩,
    ⟨sh.memoLogK, 4, .witnessSlice (oMemo sh)⟩,
    ⟨sh.stepLogK, 1, .witnessSlice (oStep sh)⟩,
    ⟨4, 2, .publicTable classRows⟩,
    ⟨sh.arenaLogK, 4, .witnessSlice (oSort sh)⟩ ]

/-! ## Block sizes -/

/-- One past the last word a check writes: the value words of a read, the result of an `andc`. -/
def Chk.outEnd : Chk → Nat
  | .read _ _ vals => vals.foldr (fun i m => max (i + 1) m) 0
  | .andc d _ _ => d + 1
  | _ => 0

/-- Words a block of checks generated at offset `0` writes into: its size. -/
def blockNeed (cs : List Chk) : Nat := cs.foldr (fun c m => max c.outEnd m) 0

/-! ## Field views -/

/-- Fields of a node held in words `v`, `v + 1`. -/
def fT (v : Nat) : HV := .f v 0 8
def fR (v : Nat) : HV := .f v 8 16
def fA (v : Nat) : HV := .f v 32 32
def fB (v : Nat) : HV := .f (v + 1) 0 32
def fC (v : Nat) : HV := .f (v + 1) 32 32

/-- Fields of a memo row held in words `v … v + 3`. -/
def mKind (v : Nat) : HV := .f v 0 32
def mCut (v : Nat) : HV := .f v 32 32
def mSrc (v : Nat) : HV := .f (v + 1) 0 32
def mEnv (v : Nat) : HV := .f (v + 1) 32 32
def mDst (v : Nat) : HV := .f (v + 2) 0 32
def mM1 (v : Nat) : HV := .f (v + 2) 32 32
def mM2 (v : Nat) : HV := .f (v + 3) 0 32
def mM3 (v : Nat) : HV := .f (v + 3) 32 32

/-- Low and high halves of a word. -/
def lo (v : Nat) : HV := .f v 0 32
def hi (v : Nat) : HV := .f v 32 32

/-! ## Check blocks -/

/-- Read the node at `h` into `v`, `v + 1`; its tag is `t`. -/
def rdT (h : HV) (t v : Nat) : List Chk :=
  [.read T_NODE h [v, v + 1], .eq (fT v) (.cst t)]

/-- Read the node at `h` into `v`, `v + 1`; its class entry into `v + 2`, `v + 3`; it is in
class `cls` (`0` type, `1` term, `2` list). -/
def rdC (h : HV) (cls v : Nat) : List Chk :=
  [.read T_NODE h [v, v + 1], .read T_CLASS (fT v) [v + 2, v + 3], .eq (.f (v + 2) cls 1) (.cst 1)]

/-- A term node at `h` and its type field in `v + 5` (`tyOf v`). -/
def rdCT (h : HV) (v : Nat) : List Chk :=
  rdC h 1 v ++
    [.andc (v + 4) (SlabLin.word (v + 3))
        ((SlabLin.word (v + 1)).xor (SlabLin.shift (v + 1) (.srl 32))),
      .andc (v + 5) ((SlabLin.word (v + 1)).xor (SlabLin.word (v + 4)))
        (SlabLin.const (maskW 32))]

def tyOf (v : Nat) : HV := .f (v + 5) 0 32

/-- The `cut` a memo row must carry: a value, or one more than a value. -/
inductive CutS where
  | eq (x : HV)
  | succ (x : HV)
  deriving Repr, Inhabited

def cutChk (v : Nat) : CutS → Chk
  | .eq x => .eq (mCut v) x
  | .succ x => .add x 1 (mCut v)

/-- Memo row `p` (read into `v … v + 3`) has this kind and key. -/
def memoIs (p : HV) (kind : Nat) (src env : HV) (cut : CutS) (v : Nat) : List Chk :=
  [.read T_MEMO p [v, v + 1, v + 2, v + 3], .eq (mKind v) (.cst kind), .eq (mSrc v) src,
    .eq (mEnv v) env, cutChk v cut]

/-- `ptrOk`: an older memo row with this kind and key; its result is `mDst v`. -/
def ptr (j : Nat) (p : HV) (kind : Nat) (src env : HV) (cut : CutS) (v : Nat) : List Chk :=
  .lt p (.cst j) :: memoIs p kind src env cut v

/-- The sorted-arena entry of row `h`, read into `v … v + 3`: its key is the row's two words
and its back pointer is `h`. -/
def sortRd (sh : ZkHolShape) (h v : Nat) : List Chk :=
  [.read T_SORT (hi (oArx sh + h)) [v, v + 1, v + 2, v + 3],
    .eq (.f v 0 64) (.f (oNode sh + 2 * h) 0 64),
    .eq (.f (v + 1) 0 64) (.f (oNode sh + 2 * h + 1) 0 64),
    .eq (lo (v + 2)) (.cst h)]

/-- `rowOk` of arena row `h`, its canonical form, its sorted entry and (for an abstraction)
`absCovered`, with its block at `b`: the sorted entry in `b … b + 3`, lookups from `b + 4`. -/
def arenaChksAt (sh : ZkHolShape) (h b : Nat) : List Chk :=
  let tb := sh.rows.getD h (0, 0)
  let t := tb.1
  let br := tb.2
  let o := oNode sh + 2 * h
  let v := b + 4
  let nn := sh.names.length
  let ns := sh.strs.length
  let hh := HV.cst h
  [.eq (fT o) (.cst t), .eq (.f o 24 8) (.cst 0)] ++ sortRd sh h b ++
  match t with
  | 0 => [.lt (fA o) (.cst ns), .eq (fR o) (.cst 0), .eq (fB o) (.cst 0), .eq (fC o) (.cst 0)]
  | 1 => [.lt (fA o) (.cst nn), .eq (fR o) (.cst 0), .eq (fB o) (.cst 0), .eq (fC o) (.cst 0)]
  | 2 => [.lt (fA o) (.cst nn), .lt (fB o) hh] ++ rdC (fB o) 0 v ++
      [.eq (fR o) (.cst 0), .eq (fC o) (.cst 0)]
  | 3 => [.lt (fA o) (.cst nn), .lt (fB o) hh, .lt (fC o) hh] ++ rdC (fB o) 0 v ++
      rdC (fC o) 0 (v + 4) ++ [.eq (fR o) (.cst 0)]
  | 4 => [.lt (fA o) (.cst nn), .lt (fB o) hh] ++ rdC (fB o) 0 v ++
      [.eq (fR o) (.cst 0), .eq (fC o) (.cst 0)]
  | 5 => [.lt (fA o) (.cst nn), .lt (fB o) hh] ++ rdC (fB o) 0 v ++
      [.eq (fR o) (.cst 0), .eq (fC o) (.cst 0)]
  | 6 => [.lt (fB o) hh] ++ rdC (fB o) 0 v ++ [.add (fA o) 1 (fR o), .eq (fC o) (.cst 0)]
  | 7 => [.lt (fA o) hh, .lt (fB o) hh, .lt (fC o) hh] ++ rdCT (fA o) v ++ rdCT (fB o) (v + 6) ++
      rdC (fC o) 0 (v + 12) ++ rdT (tyOf v) 3 (v + 16) ++
      [.eq (fA (v + 16)) (.cst NAME_ARROW), .eq (fB (v + 16)) (tyOf (v + 6)),
        .eq (fC (v + 16)) (fC o)] ++
      (if br = 0 then [.le (fR (v + 6)) (fR v), .eq (fR o) (fR v)]
       else [.lt (fR v) (fR (v + 6)), .eq (fR o) (fR (v + 6))])
  | 8 => [.lt (fA o) hh, .lt (fB o) hh, .lt (fC o) hh] ++ rdC (fA o) 0 v ++ rdCT (fB o) (v + 4) ++
      rdT (fC o) 3 (v + 10) ++
      [.eq (fA (v + 10)) (.cst NAME_ARROW), .eq (fB (v + 10)) (fA o),
        .eq (fC (v + 10)) (tyOf (v + 4))] ++
      (if br = 0 then [.eq (fR (v + 4)) (.cst 0), .eq (fR o) (.cst 0)]
       else [.add (fR o) 1 (fR (v + 4))]) ++
      memoIs (lo (oArx sh + h)) 3 (fB o) (fA o) (.eq (.cst 0)) (v + 12)
  | 9 => [.eq (fA o) (.cst 0), .eq (fR o) (.cst 0), .eq (fB o) (.cst 0), .eq (fC o) (.cst 0)]
  | 10 => [.lt (fA o) hh, .lt (fB o) hh] ++ rdCT (fA o) v ++ rdC (fB o) 2 (v + 6) ++
      rdT (tyOf v) 1 (v + 10) ++
      [.eq (fA (v + 10)) (.cst NAME_BOOL), .eq (fR v) (.cst 0), .eq (fR o) (.cst 0),
        .eq (fC o) (.cst 0)]
  | _ => [.fail]

/-- Start of the block of arena row `h`. -/
def blkA (sh : ZkHolShape) (h : Nat) : Nat :=
  oBlkA sh + ((List.range h).map fun i => blockNeed (arenaChksAt sh i 0)).sum

def arenaChks (sh : ZkHolShape) (h : Nat) : List Chk := arenaChksAt sh h (blkA sh h)

/-- Environment blocks: four words per type entry (`rdC`), then eight per term entry (`rdT`,
`rdCT`). -/
def oBlkE (sh : ZkHolShape) : Nat := blkA sh (nN sh)
def oBlkF (sh : ZkHolShape) : Nat := oBlkE sh + 4 * nTyE sh

/-- `envsOk` for entry `i` of type environment `e`. -/
def tyEnvChks (sh : ZkHolShape) (e i : Nat) : List Chk :=
  let g := tyG sh e i
  .lt (lo (oEnv sh + g)) (.cst sh.strs.length) :: rdC (hi (oEnv sh + g)) 0 (oBlkE sh + 4 * g)

/-- `envsOk` for entry `i` of term environment `e`. -/
def fvEnvChks (sh : ZkHolShape) (e i : Nat) : List Chk :=
  let g := fvG sh e i
  let v := oBlkF sh + 8 * (g - nTyE sh)
  rdT (lo (oEnv sh + g)) 5 v ++ rdCT (hi (oEnv sh + g)) (v + 2) ++
    [.eq (tyOf (v + 2)) (fB v), .eq (fR (v + 2)) (.cst 0)]

def envChks (sh : ZkHolShape) : List Chk :=
  ((List.range sh.tyEnvLens.length).flatMap fun e =>
      (List.range (sh.tyEnvLens.getD e 0)).flatMap fun i => tyEnvChks sh e i) ++
  ((List.range sh.fvEnvLens.length).flatMap fun e =>
      (List.range (sh.fvEnvLens.getD e 0)).flatMap fun i => fvEnvChks sh e i)

/-- An environment lookup at key value `key`: entry `found - 1` is the first with this key and
`dst` its value, or (`found = 0`) no entry has it and `dst = src`. `keyOf g`, `valOf g` are the
key and value of global entry `g`. -/
def envLook (len found : Nat) (gOf : Nat → Nat) (eW : Nat → Nat) (key dst src : HV) :
    List Chk :=
  if found = 0 then
    (List.range len).map (fun i => .ne (lo (eW (gOf i))) key) ++ [.eq dst src]
  else if found - 1 < len then
    (List.range (found - 1)).map (fun i => .ne (lo (eW (gOf i))) key) ++
      [.eq (lo (eW (gOf (found - 1)))) key, .eq dst (hi (eW (gOf (found - 1))))]
  else [.fail]

/-- `memoOk` of memo row `j`. Its words are `E … E + 3`; lookups go to `v …`: source node `v`,
environment node `v + 6`, result node `v + 10`, pointed rows `v + 12`, `v + 16`, `v + 20`. -/
def memoBody (sh : ZkHolShape) (j : Nat) (m : MemoT) (E v : Nat) : List Chk :=
  let src := mSrc E
  let env := mEnv E
  let cut := mCut E
  let dst := mDst E
  let p1 := mM1 E
  let p2 := mM2 E
  let p3 := mM3 E
  let z := CutS.eq (.cst 0)
  let st := m.stag
  let br := m.br
  match m.kind with
  | 0 =>
    if 4 ≤ st ∧ st ≤ 8 then
      rdT src st v ++ rdC env 1 (v + 6) ++
      (if br = 0 then [.le (fR v) cut, .eq dst src] else
        .lt cut (fR v) ::
        match st with
        | 6 =>
          if br = 1 then [.eq (fA v) cut, .eq dst env]
          else if br = 2 then
            [.lt cut (fA v)] ++ rdT dst 6 (v + 10) ++
              [.add (fA (v + 10)) 1 (fA v), .eq (fB (v + 10)) (fB v)]
          else [.lt (fA v) cut, .eq dst src]
        | 7 =>
          ptr j p1 0 (fA v) env (.eq cut) (v + 12) ++ ptr j p2 0 (fB v) env (.eq cut) (v + 16) ++
            rdT dst 7 (v + 10) ++
            [.eq (fA (v + 10)) (mDst (v + 12)), .eq (fB (v + 10)) (mDst (v + 16)),
              .eq (fC (v + 10)) (fC v)]
        | 8 =>
          ptr j p1 0 (fB v) env (.succ cut) (v + 12) ++ rdT dst 8 (v + 10) ++
            [.eq (fA (v + 10)) (fA v), .eq (fB (v + 10)) (mDst (v + 12)),
              .eq (fC (v + 10)) (fC v)]
        | _ => [.eq dst src])
    else [.fail]
  | 1 =>
    rdT env 5 (v + 6) ++
    match st with
    | 5 =>
      rdT src 5 v ++
      (if br = 1 then
        [.eq (fA v) (fA (v + 6)), .eq (fB v) (fB (v + 6))] ++ rdT dst 6 (v + 10) ++
          [.eq (fA (v + 10)) cut, .eq (fB (v + 10)) (fB (v + 6))]
      else [.ne src env, .eq dst src])
    | 4 => rdT src 4 v ++ [.eq dst src]
    | 6 => rdT src 6 v ++ [.eq dst src]
    | 7 =>
      rdT src 7 v ++ ptr j p1 1 (fA v) env (.eq cut) (v + 12) ++
        ptr j p2 1 (fB v) env (.eq cut) (v + 16) ++ rdT dst 7 (v + 10) ++
        [.eq (fA (v + 10)) (mDst (v + 12)), .eq (fB (v + 10)) (mDst (v + 16)),
          .eq (fC (v + 10)) (fC v)]
    | 8 =>
      rdT src 8 v ++ ptr j p1 1 (fB v) env (.succ cut) (v + 12) ++ rdT dst 8 (v + 10) ++
        [.eq (fA (v + 10)) (fA v), .eq (fB (v + 10)) (mDst (v + 12)), .eq (fC (v + 10)) (fC v)]
    | _ => [.fail]
  | 2 =>
    rdT env 5 (v + 6) ++
    match st with
    | 5 => rdT src 5 v ++ [.ne src env]
    | 4 => rdT src 4 v
    | 6 => rdT src 6 v
    | 7 => rdT src 7 v ++ ptr j p1 2 (fA v) env z (v + 12) ++ ptr j p2 2 (fB v) env z (v + 16)
    | 8 => rdT src 8 v ++ ptr j p1 2 (fB v) env z (v + 12)
    | _ => [.fail]
  | 3 =>
    if 4 ≤ st ∧ st ≤ 8 then
      rdT src st v ++
      (if br = 0 then [.le (fR v) cut] else
        .lt cut (fR v) ::
        match st with
        | 6 => if br = 1 then [.ne (fA v) cut] else [.eq (fB v) env]
        | 7 => ptr j p1 3 (fA v) env (.eq cut) (v + 12) ++ ptr j p2 3 (fB v) env (.eq cut) (v + 16)
        | 8 => ptr j p1 3 (fB v) env (.succ cut) (v + 12)
        | _ => [])
    else [.fail]
  | 4 =>
    match st with
    | 0 =>
      rdT src 0 v ++ .eq env (.cst m.env) ::
        envLook (sh.tyEnvLens.getD m.env 0) m.found (tyG sh m.env) (fun g => oEnv sh + g)
          (fA v) dst src
    | 1 => rdT src 1 v ++ [.eq dst src]
    | 2 =>
      rdT src 2 v ++ ptr j p1 4 (fB v) env z (v + 12) ++ rdT dst 2 (v + 10) ++
        [.eq (fA (v + 10)) (fA v), .eq (fB (v + 10)) (mDst (v + 12))]
    | 3 =>
      rdT src 3 v ++ ptr j p1 4 (fB v) env z (v + 12) ++ ptr j p2 4 (fC v) env z (v + 16) ++
        rdT dst 3 (v + 10) ++
        [.eq (fA (v + 10)) (fA v), .eq (fB (v + 10)) (mDst (v + 12)),
          .eq (fC (v + 10)) (mDst (v + 16))]
    | _ => [.fail]
  | 5 =>
    match st with
    | 4 =>
      rdT src 4 v ++ ptr j p1 4 (fB v) env z (v + 12) ++ rdT dst 4 (v + 10) ++
        [.eq (fA (v + 10)) (fA v), .eq (fB (v + 10)) (mDst (v + 12))]
    | 5 =>
      rdT src 5 v ++ ptr j p1 4 (fB v) env z (v + 12) ++ rdT dst 5 (v + 10) ++
        [.eq (fA (v + 10)) (fA v), .eq (fB (v + 10)) (mDst (v + 12))]
    | 6 =>
      rdT src 6 v ++ ptr j p1 4 (fB v) env z (v + 12) ++ rdT dst 6 (v + 10) ++
        [.eq (fA (v + 10)) (fA v), .eq (fB (v + 10)) (mDst (v + 12))]
    | 7 =>
      rdT src 7 v ++ ptr j p1 5 (fA v) env z (v + 12) ++ ptr j p2 5 (fB v) env z (v + 16) ++
        ptr j p3 4 (fC v) env z (v + 20) ++ rdT dst 7 (v + 10) ++
        [.eq (fA (v + 10)) (mDst (v + 12)), .eq (fB (v + 10)) (mDst (v + 16)),
          .eq (fC (v + 10)) (mDst (v + 20))]
    | 8 =>
      rdT src 8 v ++ ptr j p1 4 (fA v) env z (v + 12) ++ ptr j p2 5 (fB v) env z (v + 16) ++
        ptr j p3 4 (fC v) env z (v + 20) ++ rdT dst 8 (v + 10) ++
        [.eq (fA (v + 10)) (mDst (v + 12)), .eq (fB (v + 10)) (mDst (v + 16)),
          .eq (fC (v + 10)) (mDst (v + 20))]
    | _ => [.fail]
  | 6 =>
    match st with
    | 5 =>
      rdT src 5 v ++ .eq env (.cst m.env) ::
        envLook (sh.fvEnvLens.getD m.env 0) m.found (fvG sh m.env) (fun g => oEnv sh + g)
          src dst src
    | 4 => rdT src 4 v ++ [.eq dst src]
    | 6 => rdT src 6 v ++ [.eq dst src]
    | 7 =>
      rdT src 7 v ++ ptr j p1 6 (fA v) env z (v + 12) ++ ptr j p2 6 (fB v) env z (v + 16) ++
        rdT dst 7 (v + 10) ++
        [.eq (fA (v + 10)) (mDst (v + 12)), .eq (fB (v + 10)) (mDst (v + 16)),
          .eq (fC (v + 10)) (fC v)]
    | 8 =>
      rdT src 8 v ++ ptr j p1 6 (fB v) env z (v + 12) ++ rdT dst 8 (v + 10) ++
        [.eq (fA (v + 10)) (fA v), .eq (fB (v + 10)) (mDst (v + 12)), .eq (fC (v + 10)) (fC v)]
    | _ => [.fail]
  | 7 =>
    if st = 10 then
      rdT src 10 v ++ (if br = 0 then [.eq env (fA v)] else ptr j p1 7 (fB v) env z (v + 12))
    else [.fail]
  | 8 =>
    match st with
    | 9 => rdT src 9 v
    | 10 =>
      rdT src 10 v ++
        (if br = 0 then [.add (fA v) 1 cut] else ptr j p1 7 env (fA v) z (v + 12)) ++
        ptr j p2 8 (fB v) env (.eq cut) (v + 16)
    | _ => [.fail]
  | 9 =>
    match st with
    | 9 => rdT src 9 v
    | 10 => rdT src 10 v ++ ptr j p1 2 (fA v) env z (v + 12) ++ ptr j p2 9 (fB v) env z (v + 16)
    | _ => [.fail]
  | 10 =>
    match st with
    | 9 => rdT src 9 v
    | 10 =>
      rdT src 10 v ++
        (if br = 0 then [.eq cut (.cst 0)] else [.ne cut (.cst 0)]) ++
        ptr j p1 (if br = 0 then 6 else 5) (fA v) env z (v + 12) ++
        ptr j p2 7 dst (mDst (v + 12)) z (v + 16) ++
        ptr j p3 10 (fB v) env (.eq cut) (v + 20) ++ [.eq (mDst (v + 20)) dst]
    | _ => [.fail]
  | _ => [.fail]

def oBlkM (sh : ZkHolShape) : Nat := oBlkF sh + 8 * nFvE sh

/-- Start of the block of memo row `j`. -/
def blkM (sh : ZkHolShape) (j : Nat) : Nat :=
  oBlkM sh + ((List.range j).map fun i =>
    blockNeed (memoBody sh i (sh.memo.getD i default) (oMemo sh + 4 * i) 0)).sum

def memoChks (sh : ZkHolShape) (j : Nat) : List Chk :=
  let m := sh.memo.getD j default
  let E := oMemo sh + 4 * j
  .eq (mKind E) (.cst m.kind) :: memoBody sh j m E (blkM sh j)

/-- `eqParts c` read into `v … v + 13`: `(l, r, α)` are `eL v`, `eR v`, `eA v`. -/
def eqP (c : HV) (v : Nat) : List Chk :=
  rdT c 7 v ++ rdT (fA v) 7 (v + 2) ++ rdT (fA (v + 2)) 4 (v + 4) ++
    rdT (fC (v + 2)) 3 (v + 6) ++ rdT (fB (v + 4)) 3 (v + 8) ++
    [.eq (fA (v + 4)) (.cst NAME_EQ), .eq (fA (v + 6)) (.cst NAME_ARROW),
      .eq (fA (v + 8)) (.cst NAME_ARROW), .eq (fB (v + 8)) (fB (v + 6)),
      .eq (fC (v + 8)) (fC (v + 2))] ++
    rdT (fC (v + 6)) 1 (v + 10) ++ [.eq (fA (v + 10)) (.cst NAME_BOOL)] ++
    rdT (fC v) 1 (v + 12) ++ [.eq (fA (v + 12)) (.cst NAME_BOOL)]

def eL (v : Nat) : HV := fB (v + 2)
def eR (v : Nat) : HV := fB v
def eA (v : Nat) : HV := fB (v + 6)

/-- Premise `p < k` and its sequent in word `u`. -/
def prem (k : Nat) (p : HV) (u : Nat) : List Chk := [.lt p (.cst k), .read T_STEP p [u]]

def sHyps (u : Nat) : HV := lo u
def sConcl (u : Nat) : HV := hi u

/-- Memo row `p` with this kind, key and result. -/
def memoD (p : HV) (kind : Nat) (src env : HV) (cut : CutS) (dst : HV) (v : Nat) : List Chk :=
  memoIs p kind src env cut v ++ [.eq (mDst v) dst]

/-- The handle of public row `i`. -/
def emb (sh : ZkHolShape) (i : Nat) : HV := lo (oEmb sh + i)

/-- `ruleOk` of step `k`; lookups start at `u`. -/
def ruleChks (sh : ZkHolShape) (k rule ax : Nat) (X u : Nat) (hyps concl : HV) : List Chk :=
  let p0 := lo X
  let p1 := hi X
  let aux := lo (X + 1)
  let o1 := hi (X + 1)
  let o2 := lo (X + 2)
  let o3 := hi (X + 2)
  let o4 := lo (X + 3)
  let z := CutS.eq (.cst 0)
  match rule with
  | 0 => eqP concl u ++ [.eq (eL u) (eR u)]
  | 1 =>
    let a := u + 2
    let b := u + 16
    let c := u + 30
    prem k p0 u ++ prem k p1 (u + 1) ++ eqP (sConcl u) a ++ eqP (sConcl (u + 1)) b ++
      eqP concl c ++
      [.eq (eR a) (eL b), .eq (eA a) (eA b), .eq (eL c) (eL a), .eq (eR c) (eR b),
        .eq (eA c) (eA a)] ++
      memoIs o1 8 (sHyps u) hyps z (u + 44) ++ memoIs o2 8 (sHyps (u + 1)) hyps z (u + 48)
  | 2 =>
    let a := u + 2
    let b := u + 16
    let c := u + 30
    prem k p0 u ++ prem k p1 (u + 1) ++ eqP (sConcl u) a ++ eqP (sConcl (u + 1)) b ++
      eqP concl c ++ rdT (eA a) 3 (u + 44) ++
      [.eq (fA (u + 44)) (.cst NAME_ARROW), .eq (eA b) (fB (u + 44)),
        .eq (eA c) (fC (u + 44))] ++
      rdT (eL c) 7 (u + 46) ++
      [.eq (fA (u + 46)) (eL a), .eq (fB (u + 46)) (eL b), .eq (fC (u + 46)) (fC (u + 44))] ++
      rdT (eR c) 7 (u + 48) ++
      [.eq (fA (u + 48)) (eR a), .eq (fB (u + 48)) (eR b), .eq (fC (u + 48)) (fC (u + 44))] ++
      memoIs o1 8 (sHyps u) hyps z (u + 50) ++ memoIs o2 8 (sHyps (u + 1)) hyps z (u + 54)
  | 3 =>
    let x := u + 1
    let a := u + 3
    let c := u + 17
    prem k p0 u ++ rdT aux 5 x ++ eqP (sConcl u) a ++ eqP concl c ++
      rdT (eL c) 8 (u + 31) ++ rdT (eR c) 8 (u + 33) ++ rdT (eA c) 3 (u + 35) ++
      [.eq (fA (u + 35)) (.cst NAME_ARROW), .eq (fB (u + 35)) (fB x), .eq (fC (u + 35)) (eA a),
        .eq (fA (u + 31)) (fB x), .eq (fA (u + 33)) (fB x), .eq (fC (u + 31)) (eA c),
        .eq (fC (u + 33)) (eA c)] ++
      memoD o1 1 (eL a) aux z (fB (u + 31)) (u + 37) ++
      memoD o2 1 (eR a) aux z (fB (u + 33)) (u + 41) ++
      memoIs o3 9 (sHyps u) aux z (u + 45) ++ memoIs o4 8 (sHyps u) hyps z (u + 49)
  | 4 =>
    eqP concl u ++ rdT (eL u) 7 (u + 14) ++ rdT (fA (u + 14)) 8 (u + 16) ++
      [.eq (fC (u + 14)) (eA u)] ++ rdT (fC (u + 16)) 3 (u + 18) ++
      [.eq (fA (u + 18)) (.cst NAME_ARROW), .eq (fB (u + 18)) (fA (u + 16)),
        .eq (fC (u + 18)) (eA u)] ++
      memoD o1 0 (fB (u + 16)) (fB (u + 14)) z (eR u) (u + 20)
  | 5 => memoIs o1 7 hyps concl z u
  | 6 =>
    prem k p0 u ++ prem k p1 (u + 1) ++ eqP (sConcl u) (u + 2) ++ rdT (eA (u + 2)) 1 (u + 16) ++
      [.eq (fA (u + 16)) (.cst NAME_BOOL), .eq (eL (u + 2)) (sConcl (u + 1)),
        .eq (eR (u + 2)) concl] ++
      memoIs o1 8 (sHyps u) hyps z (u + 18) ++ memoIs o2 8 (sHyps (u + 1)) hyps z (u + 22)
  | 7 =>
    prem k p0 u ++ prem k p1 (u + 1) ++ eqP concl (u + 2) ++ rdT (eA (u + 2)) 1 (u + 16) ++
      [.eq (fA (u + 16)) (.cst NAME_BOOL), .eq (eL (u + 2)) (sConcl u),
        .eq (eR (u + 2)) (sConcl (u + 1))] ++
      memoIs o1 8 (sHyps u) hyps (.succ (sConcl (u + 1))) (u + 18) ++
      memoIs o2 8 (sHyps (u + 1)) hyps (.succ (sConcl u)) (u + 22)
  | 8 =>
    prem k p0 u ++ memoD o1 6 (sConcl u) aux z concl (u + 1) ++
      memoD o2 10 (sHyps u) aux z hyps (u + 5)
  | 9 =>
    prem k p0 u ++ memoD o1 5 (sConcl u) aux z concl (u + 1) ++
      memoD o2 10 (sHyps u) aux (.eq (.cst 1)) hyps (u + 5)
  | 10 =>
    match sh.axioms[ax]? with
    | some (pa, pc) =>
      [.eq aux (.cst ax), .eq (emb sh pc) concl] ++ memoIs o1 8 (emb sh pa) hyps z u
    | none => [.fail]
  | _ => [.fail]

/-- `stepOk` of step `k`, with its block at `v`. -/
def stepChksAt (sh : ZkHolShape) (k v : Nat) : List Chk :=
  let rs := sh.steps.getD k (0, 0)
  let S := oStep sh + k
  let X := oStx sh + 4 * k
  let hyps := lo S
  let concl := hi S
  rdCT concl v ++ rdT (tyOf v) 1 (v + 6) ++
    [.eq (fA (v + 6)) (.cst NAME_BOOL), .eq (fR v) (.cst 0)] ++ rdC hyps 2 (v + 8) ++
    ruleChks sh k rs.1 rs.2 X (v + 12) hyps concl

def oBlkS (sh : ZkHolShape) : Nat := blkM sh (nM sh)

/-- Start of the block of step `k`. -/
def blkS (sh : ZkHolShape) (k : Nat) : Nat :=
  oBlkS sh + ((List.range k).map fun i => blockNeed (stepChksAt sh i 0)).sum

def stepChks (sh : ZkHolShape) (k : Nat) : List Chk := stepChksAt sh k (blkS sh k)

def oBlkP (sh : ZkHolShape) : Nat := blkS sh (nS sh)

/-- Which fields of a public row are literals (`1`) or earlier rows (`2`), by tag. -/
def fieldKind (t pos : Nat) : Nat :=
  match t, pos with
  | 0, 0 | 1, 0 | 2, 0 | 3, 0 | 4, 0 | 5, 0 | 6, 0 => 1
  | 2, 1 | 3, 1 | 3, 2 | 4, 1 | 5, 1 | 6, 1 => 2
  | 7, _ | 8, _ => if pos < 3 then 2 else 0
  | 10, 0 | 10, 1 => 2
  | _, _ => 0

def fieldChk (sh : ZkHolShape) (t pos : Nat) (fld : PubField) (got : HV) (i : Nat) : List Chk :=
  match fieldKind t pos, fld with
  | 0, _ => []
  | 1, .lit n => [.eq got (.cst n)]
  | 2, .row x => if x < i ∧ x < 2 ^ 32 then [.eq got (emb sh x)] else [.fail]
  | _, _ => [.fail]

/-- Public row `i` is the arena row at its private handle. -/
def pubChks (sh : ZkHolShape) (i : Nat) : List Chk :=
  let r := sh.pub.getD i default
  let v := oBlkP sh + 2 * i
  if r.tag ≤ 10 then
    rdT (emb sh i) r.tag v ++ fieldChk sh r.tag 0 r.a (fA v) i ++
      fieldChk sh r.tag 1 r.b (fB v) i ++ fieldChk sh r.tag 2 r.c (fC v) i
  else [.fail]

/-- The public tables of names and strings are well formed. -/
def tbOk (sh : ZkHolShape) : Bool :=
  decide (sh.names[NAME_EQ]? = some eqName) && decide (sh.names[NAME_ARROW]? = some arrowName) &&
    decide (sh.names[NAME_BOOL]? = some boolName) && decide sh.names.Nodup &&
    decide sh.strs.Nodup

def targetChks (sh : ZkHolShape) : List Chk :=
  let (tk, th, tc) := sh.target
  if tk < nS sh ∧ th < nP sh ∧ tc < nP sh then
    [.eq (lo (oStep sh + tk)) (emb sh th), .eq (hi (oStep sh + tk)) (emb sh tc)]
  else [.fail]

def axiomsOk (sh : ZkHolShape) : Bool :=
  sh.axioms.all fun p => decide (p.1 < nP sh) && decide (p.2 < nP sh)

def padChks (sh : ZkHolShape) : List Chk :=
  (List.range (NK sh - nN sh)).map (fun i => .eq (fT (oNode sh + 2 * (nN sh + i))) (.cst 255)) ++
  (List.range (MK sh - nM sh)).map (fun i => .eq (mKind (oMemo sh + 4 * (nM sh + i))) (.cst 255))

def sortChks (sh : ZkHolShape) : List Chk :=
  (List.range (NK sh - 1)).map fun i =>
    .lt128 (oSort sh + 4 * i) (oSort sh + 4 * i + 1) (oSort sh + 4 * (i + 1))
      (oSort sh + 4 * (i + 1) + 1)

def allChks (sh : ZkHolShape) : List Chk :=
  (if tbOk sh && axiomsOk sh then [] else [.fail]) ++ padChks sh ++ sortChks sh ++
    (List.range (nN sh)).flatMap (arenaChks sh) ++ envChks sh ++
    (List.range (nM sh)).flatMap (memoChks sh) ++ (List.range (nS sh)).flatMap (stepChks sh) ++
    (List.range (nP sh)).flatMap (pubChks sh) ++ targetChks sh

def oAux (sh : ZkHolShape) : Nat := oBlkP sh + 2 * nP sh

/-- **The zkHOL checker circuit** of a public shape. -/
def zkHolSlabCircuit (sh : ZkHolShape) : SlabCircuit :=
  chkCircuit (oAux sh) (tablesOf sh) (allChks sh)

/-! ## Decoding the word trace -/

def decNode (w0 w1 : BitVec 64) : Node :=
  ⟨UInt8.ofNat (w0.toNat % 256), UInt16.ofNat (w0.toNat / 256 % 65536),
    UInt32.ofNat (w0.toNat / 2 ^ 32), UInt32.ofNat (w1.toNat % 2 ^ 32),
    UInt32.ofNat (w1.toNat / 2 ^ 32)⟩

section Decode
variable (sh : ZkHolShape) (w : Nat → BitVec 64)

def decAr : List Node :=
  (List.range (nN sh)).map fun h => decNode (w (oNode sh + 2 * h)) (w (oNode sh + 2 * h + 1))

def decMemo (j : Nat) : MRow :=
  let E := oMemo sh + 4 * j
  ⟨(mKind E).val w, (mSrc E).val w, (mEnv E).val w, (mCut E).val w, (mDst E).val w,
    (mM1 E).val w, (mM2 E).val w, (mM3 E).val w⟩

def decEnvEntry (g : Nat) : Nat × Nat := ((lo (oEnv sh + g)).val w, (hi (oEnv sh + g)).val w)

def decW : Witness :=
  ⟨decAr sh w, ⟨sh.names, sh.strs⟩, (List.range (nM sh)).map (decMemo sh w),
    (List.range sh.tyEnvLens.length).map (fun e =>
      (List.range (sh.tyEnvLens.getD e 0)).map fun i => decEnvEntry sh w (tyG sh e i)),
    (List.range sh.fvEnvLens.length).map (fun e =>
      (List.range (sh.fvEnvLens.getD e 0)).map fun i => decEnvEntry sh w (fvG sh e i))⟩

def decStep (k : Nat) : Step :=
  let S := oStep sh + k
  let X := oStx sh + 4 * k
  ⟨(sh.steps.getD k (0, 0)).1, (lo X).val w, (hi X).val w, (lo (X + 1)).val w, (lo S).val w,
    (hi S).val w, (hi (X + 1)).val w, (lo (X + 2)).val w, (hi (X + 2)).val w,
    (lo (X + 3)).val w⟩

/-- The proof DAG a word trace denotes. -/
def decDag : Dag :=
  ⟨decW sh w, sh.axioms.map (fun p => ((emb sh p.1).val w, (emb sh p.2).val w)),
    (List.range (nS sh)).map (decStep sh w)⟩

end Decode

/-! ## The public statement -/

/-- The public rows as an arena of their own: child fields hold public row indices. -/
def pubAr (sh : ZkHolShape) : List Node :=
  sh.pub.map fun r => ⟨UInt8.ofNat r.tag, 0, UInt32.ofNat r.a.n, UInt32.ofNat r.b.n,
    UInt32.ofNat r.c.n⟩

def pubTb (sh : ZkHolShape) : Tables := ⟨sh.names, sh.strs⟩

def pubAxs (sh : ZkHolShape) : List (List Term × Term) :=
  sh.axioms.map fun p => (decL (pubAr sh) (pubTb sh) p.1, decTm (pubAr sh) (pubTb sh) p.2)

def pubHyps (sh : ZkHolShape) : List Term := decL (pubAr sh) (pubTb sh) sh.target.2.1

def pubConcl (sh : ZkHolShape) : Term := decTm (pubAr sh) (pubTb sh) sh.target.2.2

end PanZk.ZkHol.Slab
