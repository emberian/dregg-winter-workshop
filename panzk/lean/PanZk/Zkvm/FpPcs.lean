import PanZk.Zkvm.SemVmQueryPhase
import PanZk.Zkvm.FpPcsLink
import PanZk.Zkvm.FixedPointSemVmVerifier

/-! A bound one-claim uniform BinPcs verifier, including the folded bank
word query. The caller supplies a canonical plan and independently binds
the returned digest to the bank derived by the upstream hidden verifier.
This program only checks the opening against that statement. -/

namespace PanZk.Zkvm.FpPcs

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmTranscript PanZk.Zkvm.SemVmQueryPhase
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false

/-- Split r′ into a few short chunks. Region bankEq verifies every table
entry from the transcript once. The final short table repeats its entries
to keep the layout rectangular. -/
def chunks (fd : FdShape) : Nat := (fd.wv + 7) / 8
def chunkBits (fd : FdShape) : Nat := (fd.wv + chunks fd - 1) / chunks fd
def chunkSize (fd : FdShape) : Nat := 2 ^ chunkBits fd

def bankEq (rid : Nat) (fd : FdShape) : SemSrc :=
    SP.regionC rid "uniform_bank_eq" 1 1 do
  let one ← SP.const 1#64
  let i ← SP.arg0
  let count ← SP.arg1
  let p ← SP.carryIn 0
  for k in List.range (chunks fd) do
    let offset := k * chunkBits fd
    let mut eq ← SP.extConst 1
    for j in List.range (min (chunkBits fd) (fd.wv - offset)) do
      let r ← streamExt one (fd.rp (offset + j))
      eq ← SP.extMul eq (← SP.extLin 1 [(r,0), (← bitE i j,0)])
    let cell ← idx3 (← addC p (6 + 3 * k * chunkSize fd)) i
    SP.trapIf (← valBad one cell eq)
  let i1 ← SP.addK i 1#64
  SP.callNext (← SP.ltu i1 count) (← SP.const (BitVec.ofNat 64 rid)) i1 count [p]

/-- Each data row starts with a reserved pad. ReservedLayout consumes
the remaining words in row order until the logical bank is exhausted.
The committed code index places the row in the low f0 bits. -/
def bankSlot (rid f0 pad : Nat) (fd : FdShape) : SemSrc :=
    SP.regionC rid "uniform_bank_slot" 1 11 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let i ← SP.arg0
  let count ← SP.arg1
  let p ← SP.carryIn 0
  let digest ← (List.range 4).mapM fun j => SP.carryIn (1+j)
  let acc ← SP.extFromWords (← (List.range 5).mapM fun j => SP.carryIn (5+j))
  let mut index ← SP.carryIn 10
  let base ← addC p (6 + 3 * chunks fd * chunkSize fd)
  let words ← arenaWordsDyn one (← SP.add (← SP.shl base 1) (← mul5SP i)) 5
  let coeff ← SP.extFromWords words
  let chunkMask ← SP.const (BitVec.ofNat 64 (chunkSize fd - 1))
  let endCode ← SP.const (BitVec.ofNat 64 (2 ^ fd.wv))
  let dataStart ← SP.const (BitVec.ofNat 64 (2 ^ (pad + f0)))
  let y : Dsig.BinField.BinExt320 := Dsig.BinField.BinExt320.ofWords 0 1 0 0 0
  let mut weights := []
  for limb in List.range 5 do
    let mut eq ← SP.extConst 1
    for k in List.range (chunks fd) do
      let key ← SP.and chunkMask (← SP.shr index (k * chunkBits fd).toUInt8)
      let cell ← idx3 (← addC p (6 + 3 * k * chunkSize fd)) key
      let part ← readVal one cell
      eq ← if k = 0 then pure part else SP.extMul eq part
    weights := (eq, 0, y ^ limb) :: weights
    let next ← addC index (2 ^ f0)
    let rollover ← SP.addK (← SP.add dataStart (← SP.sub next endCode)) 1#64
    index ← SP.mux (← SP.ltu next endCode) next rollover
  let next ← SP.extAdd acc (← SP.extMul coeff (← SP.extLinC 0 weights))
  let hashed := (← spongeState (digest ++ words) stmtDomain).take 4
  let i1 ← SP.addK i 1#64
  let more ← SP.ltu i1 count
  let last ← SP.isZero more
  SP.trapIf (← SP.and last (← valBad last (← addC p 3) next))
  let out ← SP.callNext more (← SP.const (BitVec.ofNat 64 rid)) i1 count
    ([p] ++ hashed ++ (← SP.extToWords next) ++ [index])
  SP.mux more out (← SP.hashAlloc last (hashed.getD 0 z) (hashed.getD 1 z)
    (hashed.getD 2 z) (hashed.getD 3 z))

/-- The native verifier adds η times the word value at the start and
η times its multilinear weight at the end of the one-claim sumcheck. -/
def bankFin (rid : Nat) (fd : FdShape) (la : AdvLay) : SemSrc :=
    SP.regionC rid "binpcs_sumcheck_end" 1 0 do
  let one ← SP.const 1#64
  let pFC ← SP.arg0
  let sc ← addC pFC la.sig
  let sig ← readVal one sc
  let bank ← addC pFC (la.fe + 3)
  let eta ← streamExt one fd.eta
  let mut c ← SP.extAdd sig (← SP.extMul eta (← readVal one bank))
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
  let vmle ← readVal one (← addC bank 3)
  let rhs ← SP.extMul fe (← SP.extAdd wsum (← SP.extMul eta vmle))
  let diff ← SP.extAdd c rhs
  let badS ← extNonZero diff
  SP.trapIf badS
  return one

/-- The native Qrom148 schedule reuses a Qrom128 row's folds, but
sets target tag 3 and recomputes the number of queries. -/
def qrom148Words (r : Row) : List (BitVec 64) :=
  let words := (descriptorWordsEnc r .merged).set 4 3
  let digest := Dsig.Emit.turboShake256List (words.flatMap Dsig.Spine.BinPcsVerify.le64) paramsDomain 32
  (Dsig.Spine.BinPcsVerify.chunks 8 digest).map fun c =>
    BitVec.ofNat 64 (Dsig.Spine.BinPcsVerify.leNat c)

def openingBook (r : Row) (p : TxPlan) (pad : Nat) : SemBook :=
  let old := vpBook "uniform_child_opening" r p
  let sts := qpStages r p
  let n := sts.length
  let fs := fcShape r p
  let fd := fdShape r p
  let la : AdvLay := ⟨2 ^ (fs.fv + fs.lir), fd.K⟩
  let bankId := 3 + 2*n + 8
  let f0 := r.folds.headD 0
  let capacity := (2 ^ f0 - 16) * (2 ^ (fd.wv - f0) - 2 ^ pad) / 5
  let entry := txEntrySrc p.lanes.length p.arena p.nq .merged (some (spCell p.arena n))
    fun sp kk ret => do
      let one ← SP.const 1#64
      let z ← SP.const 0#64
      let dc ← qpEntryMerged (qrom148Words r) p.arena sts fs fd r.powBits {} sp kk ret
      let stmt ← readCells one dc 2
      let (_, pFC) ← SP.consRead one (← SP.const (BitVec.ofNat 64 (qpHdr p.arena + 4*n)))
      let bank ← addC pFC (la.fe + 3)
      let header ← readCells one bank 3
      let count := header.getD 5 z
      SP.trapIf (← SP.or (← SP.isZero count) (← SP.ltu (← SP.const (BitVec.ofNat 64 capacity)) count))
      let tag ← SP.const 0x324b4e4142504644#64
      let initial := (← spongeState ([tag] ++ stmt ++ header) stmtDomain).take 4
      let _ ← SP.callC one (← SP.const (BitVec.ofNat 64 bankId)) z
        (← SP.const (BitVec.ofNat 64 (chunkSize fd))) [bank]
      let start ← SP.const (BitVec.ofNat 64 (2 ^ (pad + f0)))
      SP.callC one (← SP.const (BitVec.ofNat 64 (bankId + 1))) z count
        ([bank] ++ initial ++ List.replicate 5 z ++ [start])
  { old with srcs := entry :: (old.srcs.tail.dropLast ++
    [bankFin (bankId - 1) fd la, bankEq bankId fd, bankSlot (bankId+1) f0 pad fd]) }

/-- Compile one native descriptor. The caller checks the descriptor
digest against the native parameters, including tag and query count. -/
def emit (dest : String) (r : Row) (pad : Nat) (linked : Bool := false) : IO Unit := do
  let p := txPlan r (.bound .merged) 1
  let sts := qpStages r p
  let name := s!"{dest}/q{r.bitVars}"
  IO.FS.createDirAll dest
  IO.FS.writeBinFile (name ++ ".txplan") (encodeTxPlan p)
  IO.FS.writeBinFile (name ++ ".qpplan") (encodeQpPlan p.arena r.powBits .merged true sts)
  let book := openingBook r p pad
  let program := if linked then FpPcsLink.linked book (stmtCell p.arena sts.length) else book
  IO.FS.writeBinFile (name ++ ".sembook") (encodeSemBook program)
  IO.println s!"Emitted {name} for {r.queries} queries"

/-- Register a single opening verifier for the sequential leaf. The
predecessor remains a separate obligation. One opening invocation per
shape lets the Shift(0) template start at its own first physical lane. -/
def inlineLeaf (r : Row) (p : TxPlan) (pad : Nat) : SemBook :=
  let parent := FixedPointSemVmVerifier.fixedPointSemVmVerifierBook
  let offset := parent.srcs.length
  let dc := stmtCell p.arena r.folds.length
  let check : FixedPointSemVmVerifier.OpeningCheck := fun mode recFlag base ordinary acc => do
    let z ← SP.const 0#64
    let two ← SP.const 2#64
    let leaf ← SP.and (← SP.bit0 mode) (← SP.isZero recFlag)
    SP.trapIf (← SP.or (← SP.and (← SP.isZero leaf) (← SP.neZero base))
      (← SP.and leaf (← SP.ltu base two)))
    let (d0,d1,d2,d3) ← SP.hashRead leaf (← SP.sub base two)
    let _ ← FpPcsLink.checkBound offset dc leaf base ordinary (d0,d1,d2,d3)
    let extended ← FixedPointSemVmVerifier.ts12Al (acc.getD 0 z) (acc.getD 1 z)
      (acc.getD 2 z) (acc.getD 3 z) d0 d1 d2 d3
    (List.range 4).mapM fun j => SP.mux leaf (extended.getD j z) (acc.getD j z)
  let srcs := parent.srcs.set 3 (FixedPointSemVmVerifier.fpChildPlanRowWith (some check))
  { parent with
    name := "fixed_point_with_leaf_opening"
    srcs := srcs ++ FpPcsLink.relocate offset (openingBook r p pad) }

end PanZk.Zkvm.FpPcs

/-- Emit a book for a native Qrom148 slab at the supplied query count.
For the sequential counter leaf run from panzk/lean with
`lake env lean -j2 --run PanZk/Zkvm/FpPcs.lean /tmp/dww-pcs 20 190`.
The Rust harness checks the plan against the concrete opening.
The caller remains responsible for the cryptographic schedule. -/
def main (args : List String) : IO Unit := do
  let linked := args.head? == some "--linked"
  let integrated := args.head? == some "--inline"
  let [dest, bits, queries] := if linked || integrated then args.tail else args
    | throw (IO.userError "expected [--linked|--inline] output directory, bit_vars and queries")
  let some n := bits.toNat? | throw (IO.userError "invalid bit_vars")
  let some q := queries.toNat? | throw (IO.userError "invalid queries")
  unless 20 ≤ n && n ≤ 40 && 0 < q && q ≤ 1024 do
    throw (IO.userError "expected 20..40 bits and 1..1024 queries")
  let some r := PanZk.Zkvm.SemVmTranscript.shippedRow n .qrom128
    | throw (IO.userError "missing base row")
  let row := {r with queries := q}
  let pad := Nat.log2 (q + 1) + 1
  PanZk.Zkvm.FpPcs.emit dest row pad linked
  if integrated then
    let p := PanZk.Zkvm.SemVmTranscript.txPlan row (.bound .merged) 1
    let book := PanZk.Zkvm.FpPcs.inlineLeaf row p pad
    IO.FS.writeBinFile s!"{dest}/fp_with_leaf.sembook" (PanZk.Zkvm.SemVmRegionsEmit.encodeSemBook book)
    IO.println s!"Emitted fp_with_leaf.sembook with {book.srcs.length} regions"
