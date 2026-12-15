import PanZk.Zkvm.SemVmQueryPhase

/-! A bound one-claim uniform BinPcs verifier, including the folded bank
word query. The caller supplies a canonical plan and independently binds
the returned digest to the bank derived by the upstream hidden verifier.
This program only checks the opening against that statement. -/

namespace PanZk.Zkvm.FpPcs

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmTranscript PanZk.Zkvm.SemVmQueryPhase
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false

/-- After the field advice come six words for value and count, six for
the bank MLE and padding, then one six-word record per code-order term. -/
def bankTerm (rid f0 pad : Nat) (fd : FdShape) : SemSrc :=
    SP.regionC rid "uniform_bank_term" 1 10 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let i ← SP.arg0
  let count ← SP.arg1
  let p ← SP.carryIn 0
  let digest ← (List.range 4).mapM fun j => SP.carryIn (1+j)
  let acc ← SP.extFromWords (← (List.range 5).mapM fun j => SP.carryIn (5+j))
  let record ← readCells one (← idx3 (← addC p 6) i) 3
  let index := record.getD 0 z
  let row ← SP.and index (← SP.const (BitVec.ofNat 64 (2^f0 - 1)))
  let y ← SP.shr index f0.toUInt8
  let valid ← SP.ltu row (← SP.const (BitVec.ofNat 64 (2^f0 - 16)))
  SP.trapIf (← orAll [← SP.isZero valid, ← SP.neZero (← SP.shr index fd.wv.toUInt8),
    ← SP.ltu y (← SP.const (BitVec.ofNat 64 (2^pad)))])
  let mut term ← SP.extFromWords (record.drop 1)
  for j in List.range fd.wv do
    let r ← streamExt one (fd.rp j)
    let b ← bitE index j
    term ← SP.extMul term (← SP.extLin 1 [(r,0), (b,0)])
  let next ← SP.extAdd acc term
  let hashed := (← spongeState (digest ++ record) stmtDomain).take 4
  let i1 ← SP.addK i 1#64
  let more ← SP.ltu i1 count
  let last ← SP.isZero more
  SP.trapIf (← SP.and last (← valBad last (← addC p 3) next))
  let out ← SP.callNext more (← SP.const (BitVec.ofNat 64 rid)) i1 count
    ([p] ++ hashed ++ (← SP.extToWords next))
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
      SP.trapIf (← SP.or (← SP.isZero count) (← SP.neZero (← SP.shr count 32)))
      let tag ← SP.const 0x314b4e4142504644#64
      let initial := (← spongeState ([tag] ++ stmt ++ header) stmtDomain).take 4
      SP.callC one (← SP.const (BitVec.ofNat 64 bankId)) z count
        ([bank] ++ initial ++ List.replicate 5 z)
  { old with srcs := entry :: (old.srcs.tail.dropLast ++
    [bankFin (bankId - 1) fd la, bankTerm bankId (r.folds.headD 0) pad fd]) }

/-- Compile one native descriptor. The caller checks the descriptor
digest against the native parameters, including tag and query count. -/
def emit (dest : String) (r : Row) (pad : Nat) : IO Unit := do
  let p := txPlan r (.bound .merged) 1
  let sts := qpStages r p
  let name := s!"{dest}/q{r.bitVars}"
  IO.FS.createDirAll dest
  IO.FS.writeBinFile (name ++ ".txplan") (encodeTxPlan p)
  IO.FS.writeBinFile (name ++ ".qpplan") (encodeQpPlan p.arena r.powBits .merged true sts)
  IO.FS.writeBinFile (name ++ ".sembook") (encodeSemBook (openingBook r p pad))
  IO.println s!"Emitted {name} for {r.queries} queries"

end PanZk.Zkvm.FpPcs

/-- Emit a book for a native Qrom148 slab at the supplied query count.
For the sequential counter leaf run from panzk/lean with
`lake env lean -j2 --run PanZk/Zkvm/FpPcs.lean /tmp/dww-pcs 20 190`.
The Rust harness checks the plan against the concrete opening.
The caller remains responsible for the cryptographic schedule. -/
def main (args : List String) : IO Unit := do
  let [dest, bits, queries] := args
    | throw (IO.userError "expected output directory, bit_vars and queries")
  let some n := bits.toNat? | throw (IO.userError "invalid bit_vars")
  let some q := queries.toNat? | throw (IO.userError "invalid queries")
  unless 20 ≤ n && n ≤ 40 && 0 < q && q ≤ 1024 do
    throw (IO.userError "expected 20..40 bits and 1..1024 queries")
  let some r := PanZk.Zkvm.SemVmTranscript.shippedRow n .qrom128
    | throw (IO.userError "missing base row")
  PanZk.Zkvm.FpPcs.emit dest {r with queries := q} (Nat.log2 (q + 1) + 1)
