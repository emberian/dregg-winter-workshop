-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfCallRegions

/-!
# `PanZk.Zkvm.SbpfSparse`: the sBPF call book over the part of a program a run touches

`callBook` hashes and decodes every slot of a program. `sparseCallBook` commits to the program by a binary
Merkle tree (`Stmt.sparseProgDigest`) and opens the leaves the run needs, so its trace grows with the run
and not with the program. The regions that execute instructions are `callBook`'s own, but for `sbpf_call`.

**The tree.** A node's payload is eight words, its digest one compression of them. A leaf's payload is eight
slots of the code, or 64 bytes of the read-only data; an inner node's is its children's two digests. Nodes
have heap numbers: the root is `1`, the children of `h` are `2h` and `2h + 1`. The code's tree hangs below
`2`, the read-only data's below `3`, so leaf `i` of the code is `codeTag + i`, `codeTag = 2 * 2 ^ depth`, and
leaf `i` of the read-only data is `roTag + i`, `roTag = 3 * 2 ^ depth`. The depths are functions of the two
lengths, and the program's seed block holds both tags.

**Opened nodes** (`sbpf_open`, `R_23`). Row `j` of the node table has a heading `(h, parent row)` and a
payload. The payload's digest is the one its parent's payload holds for `h`, and the parent's row is earlier.
Row `0` is the root, which the entry region hashes. The rows from `roRow` on are consecutive leaves of the
read-only data: the run's window, the only read-only bytes it can load.

**The decoded table** (`sbpf_sparse_decode`, `R_9`). Entry `k` is `(slot number, row)`, and cell `dec + k` the
slot's decoded cell, in the order of basic blocks: the cell after entry `k`'s is entry `k + 1`'s, of the next
slot, or the cell `(62, 0)`, which names no region and which the lanes of the table pass over. So a lane goes on at the cell after its own, or at the one
in the high half of `d`, as it does over the whole table, and an execution lane reads nothing more than
there. A successor that the run does not take may be `trapCell`. CALLX, whose target is a register's, names
the target's entry in the advice tape (`entryCellW`).

**The touched words** (`sbpf_touched`, `R_6`). One chain binds each word's address and its values before and after the run.
The root holds the program's digest, the entry state's, that chain's and the call records', then the exit code, the
units and the number of words, and last a salt of 32 bytes: a ledger that shows its runs has zeros there. `callBook`'s root has a bus commitment instead, by which shards of one state are merged
(`GigacircuitSparseRam`); a run of this book stands alone, and its receiver checks its words against the accounts.
-/

namespace PanZk.Zkvm.SbpfSparse

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SbpfCallRegions

set_option autoImplicit false

def rOpen : Nat := 23

/-! ## 1. The header past the call tape's cell -/

/-- `(the entry table, its length)`. -/
def pcsCell : BitVec 64 := 23#64
/-- The decoded cell of no slot: `(62, 0)`. -/
def trapCell : BitVec 64 := 24#64
/-- `(the node table's headings, its rows)`. -/
def nodesCell : BitVec 64 := 25#64
/-- `(codeTag, roTag)`. -/
def tagsCell : BitVec 64 := 26#64
/-- `(the first row of the window, its first leaf)`. -/
def windowCell : BitVec 64 := 27#64
/-- `(the window's bytes, the entry of the program's entry slot)`. -/
def startCell : BitVec 64 := 28#64
/-- Two cells of salt: the run's root is under them, so whoever has the root alone learns nothing of the run. -/
def saltCell : BitVec 64 := 29#64

/-! ## 2. The opened nodes -/

/-- `R_23`: row `j` of `n`. `prev` is the heap number of the row before. -/
def openProg : SemM (W .u64) := do
  let j ← arg0W
  let n ← arg1W
  let heads ← carryInW 0
  let pays ← carryInW 1
  let roRow ← carryInW 2
  let prev ← carryInW 3
  let (h, par) ← consReadW (← (heads +w j)).toConsPtr
  let (hPar, _) ← consReadW (← (heads +w par)).toConsPtr
  let at_ ← (pays +w (← shlW j 2))
  let (p0, p1) ← consReadW at_.toConsPtr
  let (p2, p3) ← consReadW (← addKW at_ 1#64).toConsPtr
  let (p4, p5) ← consReadW (← addKW at_ 2#64).toConsPtr
  let (p6, p7) ← consReadW (← addKW at_ 3#64).toConsPtr
  let (d0, d1, d2, d3) ← hash8W p0 p1 p2 p3 p4 p5 p6 p7
  -- The parent's digest of this child: the first half of its payload for an even number, else the second.
  let side ← (h &&w (← constW 1#64))
  let up ← (pays +w (← ((← shlW par 2) ^w (← shlW side 1))))
  let (e0, e1) ← consReadW up.toConsPtr
  let (e2, e3) ← consReadW (← addKW up 1#64).toConsPtr
  let follows ← (h ^w (← addKW prev 1#64))
  let inWindow ← (roRow <w j)
  requireZerosW [← (e0 ^w d0), ← (e1 ^w d1), ← (e2 ^w d2), ← (e3 ^w d3), ← (hPar ^w (← shrW h 1)),
    ← badBit (← ~w (← (par <w j))), ← (follows &&w ⟨inWindow.id⟩)]
  let j1 ← addKW j 1#64
  let more ← (j1 <w n)
  sem_if more then callNextW (← constW (BitVec.ofNat 64 rOpen)) j1 n [heads, pays, roRow, h]
  else constW 0#64

/-! ## 3. The decoded table -/

/-- Word `(slot &&& 7)` of row `row`'s payload, as a slot of the cells from `pays`. -/
def slotOfRowW (row pc : W .u64) : SemM (W .u64) := do
  (← shlW row 3) ^w (← (pc &&w (← constW 7#64)))

/-- What the cell `have_` may be, given the cell `want` that the slot decodes to over a table that starts at
cell `0`: the same but for a successor, which is `trapCell` or the cell of an entry for the slot that `want`
names. The words are zero when it is. -/
def sameCellW (pcs m dec ctl have_ want : W .u64) : SemM (List (W .u64)) := do
  let diff ← (have_ ^w want)
  let to ← shrW have_ 32
  let rank ← (to -w dec)
  let isEntry ← (rank <w m)
  let at_ ← (pcs +w rank)
  let (pcTo, _) ← withGuard isEntry (consReadW at_.toConsPtr)
  let linked ← ((← (pcTo === (← shrW want 32))) &&w isEntry)
  let ok ← (linked ||w (← (to === (← constW trapCell))))
  -- With bit 41 the high half is an offset.
  let high ← muxW (← flagW ctl 41) (← shrW diff 32) ⟨(← ~w ok).id⟩
  return [← shlW diff 32, high]

/-- What a lane of `R_9` reads of the program: the entry's slot and its leaf's row, the next entry's slot, the numbers of
the leaf and of the next slot's (row `row1`), the slot's word and the next one's, and the slot's control word. -/
structure Fetched where
  pc : W .u64
  row : W .u64
  pcNext : W .u64
  row1 : W .u64
  h : W .u64
  h1 : W .u64
  raw : W .u64
  raw2 : W .u64
  ctl : W .u64

def fetchEntryW (pcs heads pays tab k k1 : W .u64) : SemM Fetched := do
  let (pc, row) ← consReadW (← (pcs +w k)).toConsPtr
  let (pcNext, _) ← consReadW (← (pcs +w k1)).toConsPtr
  let at_ ← slotOfRowW row pc
  let at1 ← addKW at_ 1#64
  let row1 ← shrW at1 3
  let (h, _) ← consReadW (← (heads +w row)).toConsPtr
  let (h1, _) ← consReadW (← (heads +w row1)).toConsPtr
  let raw ← slotW pays at_
  let raw2 ← slotW pays at1
  let (ctl0, _) ← consReadW (← (tab +w (← (raw &&w (← constW 0xFF#64))))).toConsPtr
  let ctl ← routeW ctl0 raw
  return { pc, row, pcNext, row1, h, h1, raw, raw2, ctl }

/-- Zero when row `row` of the `rows` opened nodes, whose number is `h`, is the leaf of slot `pc`. -/
def leafW (codeTag rows h row pc : W .u64) : SemM (W .u64) := do
  (← (h ^w (← (codeTag +w (← shrW pc 3))))) ||w (← badBit (← ~w (← (row <w rows))))

/-- The inputs of a lane of `R_9`: entry `k` of `m`, where the tables are, and the program's sizes. -/
structure DecodeIn where
  k : W .u64
  m : W .u64
  pcs : W .u64
  heads : W .u64
  pays : W .u64
  tab : W .u64
  dec : W .u64
  n : W .u64
  rows : W .u64
  codeTag : W .u64

def decodeInW : SemM DecodeIn := do
  return { k := ← arg0W, m := ← arg1W, pcs := ← carryInW 0, heads := ← carryInW 1, pays := ← carryInW 2, tab := ← carryInW 3,
           dec := ← carryInW 4, n := ← carryInW 5, rows := ← carryInW 6, codeTag := ← carryInW 7 }

/-- `R_9`: entry `k` of `m`. Its slot's leaf is open at the row it names, and the next slot's too where the
instruction takes two; the cell after its own is the next slot's or names no region. -/
def sparseDecodeProg : SemM (W .u64) := do
  let x ← decodeInW
  let k1 ← addKW x.k 1#64
  let f ← fetchEntryW x.pcs x.heads x.pays x.tab x.k k1
  let (want, immWant) ← buildW f.ctl f.raw f.raw2 f.pc x.n (← constW 0#64)
  let cell ← (x.dec +w x.k)
  let (d, imm) ← consReadW cell.toConsPtr
  let (dNext, _) ← consReadW (← addKW cell 1#64).toConsPtr
  let same ← sameCellW x.pcs x.m x.dec f.ctl d want
  let pc1 ← addKW f.pc 1#64
  let bad ← leafW x.codeTag x.rows f.h f.row f.pc
  let bad1 ← ((← leafW x.codeTag x.rows f.h1 f.row1 pc1) &&w ⟨(← flagW f.ctl 34).id⟩)
  -- The cell after: entry `k + 1`, of the next slot; or no slot's, and the table goes on past it.
  let ends ← (dNext === (← constW (BitVec.ofNat 64 (reg rNone))))
  let falls ← ((← (f.pcNext === pc1)) &&w (← (k1 <w x.m)))
  let next ← (k1 -w ⟨ends.id⟩)
  let more ← (next <w x.m)
  requireZerosW (same ++ [← (imm ^w immWant), bad, bad1, ← badBit (← ~w (← (f.pc <w x.n))), ← badBit (← ~w (← (falls ||w ends)))])
  sem_if more then callNextW (← constW (BitVec.ofNat 64 rDecode)) next x.m
    [x.pcs, x.heads, x.pays, x.tab, x.dec, x.n, x.rows, x.codeTag]
  else constW 0#64

/-- The cell of the entry the advice tape names for this step, which is of slot `pc`. -/
def entryCellW (st : St) (isReg : W .mask) (dec pc : W .u64) : SemM (W .u64) := withGuard isReg do
  let (tape, _) ← consReadW (← addKW st.cfg 2#64).toConsPtr
  let (rank, _) ← consReadW (← (tape +w (← shrW st.step 32))).toConsPtr
  let (pcs, m) ← consReadW (← constW pcsCell).toConsPtr
  let (pcTo, _) ← consReadW (← (pcs +w rank)).toConsPtr
  requireZerosW [← (pcTo ^w pc), ← badBit (← ~w (← (rank <w m)))]
  (dec +w rank)

/-! ## 4. The touched words -/

/-- `R_6`: touched word `idx`, its value before the run and after it. The checks are `dictSrc`'s; one block a word binds the
address and both values, and there is no product for a merge with another shard's run. -/
def touchedSrc : SemSrc := SP.regionC rDict "sbpf_touched" 1 7 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let idx ← SP.arg0
  let nDict ← SP.arg1
  let prevAddr ← SP.carryIn 0
  let dig ← (List.range 4).mapM fun k => SP.carryIn (1 + k)
  let recBase ← SP.carryIn 5
  let recEnd ← SP.carryIn 6
  let sw ← readCellsSP one (← SP.add recBase (← SP.shl idx 1)) 2
  let recAddr := sw.getD 0 z
  let addr ← SP.and recAddr (← SP.const (~~~7#64))
  let preV := sw.getD 1 z
  let lastAt ← SP.add recBase (← SP.shl (sw.getD 2 z) 1)
  let lw ← readCellsSP one lastAt 2
  let postV := lw.getD 1 z
  -- The word is mapped: whole within its region, or, tagged, cut by the end of the input. The
  -- digests and the order of the rows are over the address without its tag.
  let lay ← readCellsSP one (← SP.const (sbpfCfgCell + 1#64)) 2
  let gapped ← SP.bit0 (lay.getD 0 z)
  let hi ← SP.shr addr 32
  let lo ← SP.and addr (← SP.const 0xFFFFFFF8#64)
  let is := fun (k : BitVec 64) => do SP.isZero (← SP.xor hi (← SP.const k))
  let inStack ← is 2#64
  let inHeap ← is 3#64
  let inInput ← is 4#64
  let gap ← SP.and inStack gapped
  let len0 ← SP.mux inStack (lay.getD 1 z) (← SP.mux inHeap (lay.getD 2 z) (lay.getD 3 z))
  let len ← SP.mux gap (← SP.shl (lay.getD 1 z) 1) len0
  let tag ← SP.bit0 recAddr
  let whole ← SP.ltu (← SP.addK lo 7#64) len
  let unmapped ← orAllSP [
    ← SP.isZero (← SP.or (← SP.or inStack inHeap) inInput),
    ← SP.isZero (← SP.xor whole tag),
    ← SP.isZero (← SP.ltu lo len),
    ← SP.and gap (← SP.neZero (← SP.and lo (← SP.const 4096#64))),
    ← SP.and tag (← SP.not inInput),
    ← SP.neZero (← SP.and recAddr (← SP.const 6#64))]
  SP.trapIf (← orAllSP [unmapped,
    ← SP.and (← SP.neZero idx) (← SP.isZero (← SP.ltu prevAddr addr)),
    ← SP.ltu lastAt recBase, ← SP.isZero (← SP.ltu lastAt recEnd),
    ← neqWordsSP [lw.getD 0 z, lw.getD 3 z] [recAddr, z]])
  let nDig ← ts12SP one (dig.getD 0 z) (dig.getD 1 z) (dig.getD 2 z) (dig.getD 3 z) addr preV postV idx
  let idx1 ← SP.addK idx 1#64
  let more ← SP.ltu idx1 nDict
  let r ← SP.callNext more (← SP.const (BitVec.ofNat 64 rDict)) idx1 nDict ([addr] ++ nDig ++ [recBase, recEnd])
  let p ← SP.hashAlloc (← SP.isZero more) (nDig.getD 0 z) (nDig.getD 1 z) (nDig.getD 2 z) (nDig.getD 3 z)
  SP.mux more r p

/-- The region `self`: the call records' cells, two to a block; `idx` is even. A block's second cell is zero past the last. -/
def tapeHashProg (self : Nat) : SemM (W .hashPtr) := do
  let idx ← arg0W
  let n ← arg1W
  let base ← carryInW 0
  let h0 ← carryInW 1; let h1 ← carryInW 2; let h2 ← carryInW 3; let h3 ← carryInW 4
  let at_ ← (base +w idx)
  let (a, b) ← consReadW at_.toConsPtr
  let both ← ((← addKW idx 1#64) <w n)
  let at1 ← addKW at_ 1#64
  let (c, d) ← withGuard both (consReadW at1.toConsPtr)
  let nh ← hash8W h0 h1 h2 h3 a b c d
  let next ← addKW idx 2#64
  let more ← (next <w n)
  let self ← constW (BitVec.ofNat 64 self)
  sem_if more then do
    let r ← callNextW self next n [base, nh.1, nh.2.1, nh.2.2.1, nh.2.2.2]
    return r.toHashPtr
  else
    hashAllocW nh.1 nh.2.1 nh.2.2.1 nh.2.2.2

def tapeHashAt (self : Nat) : SemSrc := SemM.regionC self "sbpf_tape_hash" 1 5 (tapeHashProg self)
/-- `R_7`. -/
def tapeHashSrc : SemSrc := tapeHashAt rCodeHash

/-- `"SBPFSPRS"`: the last block of a run's root. -/
def domSparse : BitVec 64 := 0x5342504653505253#64

/-! ## 5. The entry -/

/-- `R_0`: the statement, over the seed block, the tree's root and the opened nodes. -/
def sparseEntrySrc : SemSrc := SP.region 0 "sbpf_sparse_entry" 3 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let h0 ← readCellsSP one z 4
  let sbfVer := h0.getD 1 z
  let entryPc := h0.getD 2 z
  let numSlots := h0.getD 3 z
  let pays := h0.getD 4 z
  let roLen := h0.getD 6 z
  let tapeBase := h0.getD 7 z
  let initRegs ← readCellsSP one (← SP.const 4#64) 5
  let h9 ← readCellsSP one (← SP.const 9#64) 4
  let nDict := h9.getD 0 z
  let recBase := h9.getD 1 z
  let nOps := h9.getD 2 z
  let dec := h9.getD 3 z
  let fuelBudget := h9.getD 6 z
  let tab := h9.getD 7 z
  let lay ← readCellsSP one (← SP.const sbpfCfgCell) 3
  let textVaddr := lay.getD 0 z
  let roVaddr := lay.getD 1 z
  let gaps := lay.getD 2 z
  let stackLen := lay.getD 3 z
  let heapLen := lay.getD 4 z
  let inputLen := lay.getD 5 z
  let height := (← readCellsSP one (← SP.const 21#64) 1).getD 0 z
  let more ← readCellsSP one (← SP.const callTapeCell) 7
  let callTape := more.getD 0 z
  let callCells := more.getD 1 z
  let pcs := more.getD 2 z
  let entries := more.getD 3 z
  let trapD := more.getD 4 z
  let heads := more.getD 6 z
  let rows := more.getD 7 z
  let codeTag := more.getD 8 z
  let roTag := more.getD 9 z
  let roRow := more.getD 10 z
  let firstLeaf := more.getD 11 z
  let winLen := more.getD 12 z
  let start := more.getD 13 z
  -- Every pointer, count and tag is below 2^31.
  let big ← orAllSP [entryPc, numSlots, pays, roLen, tapeBase, nDict, recBase, nOps, dec, tab, callTape, callCells,
    pcs, entries, heads, rows, codeTag, roTag, roRow, firstLeaf, winLen, start]
  let lens ← orAllSP [stackLen, heapLen, inputLen]
  let gapped ← SP.bit0 gaps
  let winOff ← SP.shl firstLeaf 6
  SP.trapIf (← orAllSP [
    ← SP.isZero (← SP.ltu sbfVer (← SP.const 4#64)),
    ← SP.isZero (← SP.ltu entryPc numSlots),
    ← SP.isZero (← SP.ltu gaps (← SP.const 2#64)),
    ← SP.ltu recBase (← SP.const (saltCell + 2#64)),
    ← SP.neZero (← SP.shr fuelBudget 31),
    ← SP.neZero (← SP.shr big 31),
    ← SP.neZero (← SP.shr lens 32),
    ← SP.and gapped (← SP.neZero (← SP.and stackLen (← SP.const 0x80000FFF#64))),
    ← SP.isZero (← SP.ltu roVaddr (← SP.const 0x200000000#64)),
    ← SP.ltu (← SP.const 0x200000000#64) (← SP.add roVaddr roLen)])

  -- The window: `winLen` bytes from byte `64 * firstLeaf`, which the rows from `roRow` on hold.
  let headRo ← SP.consRead one (← SP.add heads roRow)
  let headRoot ← SP.consRead one heads
  let startEntry ← SP.consRead one (← SP.add pcs start)
  SP.trapIf (← orAllSP [
    ← SP.ltu roLen (← SP.add winOff winLen),
    ← SP.ltu (← SP.shl rows 6) (← SP.add (← SP.shl roRow 6) winLen),
    ← SP.and (← SP.neZero winLen) (← SP.neZero (← SP.xor headRo.1 (← SP.add roTag firstLeaf))),
    ← SP.isZero (← SP.ltu one rows),
    ← SP.isZero (← SP.ltu start entries),
    ← neqWordsSP [trapD, headRoot.1, startEntry.1] [← SP.const (BitVec.ofNat 64 (reg rNone)), one, entryPc]])

  -- The program: its seed block and the tree's root, row `0` of the node table.
  let pSeed ← ts12SP one codeTag sbfVer numSlots entryPc roLen textVaddr roVaddr (← SP.add (← SP.shl roTag 1) gaps)
  let r0 ← readCellsSP one pays 4
  let top ← ts12SP one (r0.getD 0 z) (r0.getD 1 z) (r0.getD 2 z) (r0.getD 3 z) (r0.getD 4 z) (r0.getD 5 z) (r0.getD 6 z) (r0.getD 7 z)
  let progDig ← ts12SP one (pSeed.getD 0 z) (pSeed.getD 1 z) (pSeed.getD 2 z) (pSeed.getD 3 z)
    (top.getD 0 z) (top.getD 1 z) (top.getD 2 z) (top.getD 3 z)

  let _ ← SP.callRow0 one rOpTab z sbfVer [tab]
  let _ ← SP.callRow0 one rOpen one rows [heads, pays, roRow, one]
  let _ ← SP.callRow0 one rDecode z entries [pcs, heads, pays, tab, dec, numSlots, rows, codeTag]

  let rg := fun i => initRegs.getD i z
  let rH0 ← ts12SP one (← SP.const domSbpfRegs) (rg 0) (rg 1) (rg 2) (rg 3) (rg 4) (rg 5) (rg 6)
  let rH1 ← ts12SP one (rH0.getD 0 z) (rH0.getD 1 z) (rH0.getD 2 z) (rH0.getD 3 z) (rg 7) (rg 8) (rg 9) z
  let initRegsDig ← ts12SP one (rH1.getD 0 z) (rH1.getD 1 z) (rH1.getD 2 z) (rH1.getD 3 z) stackLen heapLen inputLen height

  let manual ← SP.or (← SP.isZero (← SP.xor sbfVer one)) (← SP.isZero (← SP.xor sbfVer (← SP.const 2#64)))
  let bump ← SP.mux manual z (← SP.mux gapped (← SP.const 8192#64) (← SP.const 4096#64))
  let cfg ← SP.hashAlloc one dec numSlots textVaddr bump
  let cfg1 ← SP.hashAlloc one tapeBase recBase (← SP.add pays (← SP.shl roRow 2)) winLen
  let cfg2 ← SP.consAlloc one (← SP.add roVaddr winOff) callTape
  -- A pair of cells is allocated at `p` and `p ^ 1`; the configuration is read at `cfg + 1` and `cfg + 3`.
  SP.trapIf (← neqWordsSP [cfg1, cfg2, ← SP.and cfg one] [← SP.addK cfg 2#64, ← SP.addK cfg 4#64, z])

  let opBase ← SP.add recBase (← SP.shl nDict 1)
  let recEnd ← SP.add opBase (← SP.shl nOps 1)
  let first ← SP.add dec start
  let (d, imm) ← SP.consRead one first
  let region ← SP.and (← SP.shr d 1) (← SP.const 31#64)
  let stepOutPtr ← SP.callC one region first z
    ([z] ++ (List.range 10).map rg ++ [z, opBase, cfg, d, imm])
  let (exitCode, cuUsed, finalOp, finalCfg) ← SP.hashRead one stepOutPtr
  -- Every call record was used: the next one is the tape's last cell.
  let (_, nextCall) ← SP.consRead one (← SP.addK finalCfg 4#64)
  SP.trapIf (← orAllSP [← neqWordsSP [finalOp, ← SP.addK nextCall 1#64] [recEnd, ← SP.add callTape callCells],
    ← SP.ltu fuelBudget cuUsed])
  let (t0, t1, t2, t3) ← SP.hashRead one (← SP.callC one (← SP.const (BitVec.ofNat 64 rCodeHash)) z callCells
    [callTape, ← SP.const domSbpfCalls, z, z, z])
  let callsDig ← ts12SP one t0 t1 t2 t3 callCells (← SP.const domSbpfCalls) z z

  let hasDict ← SP.neZero nDict
  let (w0, w1, w2, w3) ← SP.hashRead hasDict (← SP.callC hasDict (← SP.const (BitVec.ofNat 64 rDict)) z nDict
    ([z] ++ List.replicate 4 z ++ [recBase, recEnd]))
  let dictDig ← [w0, w1, w2, w3].mapM fun w => SP.mux hasDict w z
  let pr ← ts12SP one (progDig.getD 0 z) (progDig.getD 1 z) (progDig.getD 2 z) (progDig.getD 3 z)
    (initRegsDig.getD 0 z) (initRegsDig.getD 1 z) (initRegsDig.getD 2 z) (initRegsDig.getD 3 z)
  let dc ← ts12SP one (dictDig.getD 0 z) (dictDig.getD 1 z) (dictDig.getD 2 z) (dictDig.getD 3 z)
    (callsDig.getD 0 z) (callsDig.getD 1 z) (callsDig.getD 2 z) (callsDig.getD 3 z)
  let all ← ts12SP one (pr.getD 0 z) (pr.getD 1 z) (pr.getD 2 z) (pr.getD 3 z) (dc.getD 0 z) (dc.getD 1 z) (dc.getD 2 z) (dc.getD 3 z)
  let root ← ts12SP one (all.getD 0 z) (all.getD 1 z) (all.getD 2 z) (all.getD 3 z) (← SP.const domSparse) exitCode cuUsed nDict
  let salt ← readCellsSP one (← SP.const saltCell) 2
  let sealed ← ts12SP one (root.getD 0 z) (root.getD 1 z) (root.getD 2 z) (root.getD 3 z) (salt.getD 0 z) (salt.getD 1 z) (salt.getD 2 z) (salt.getD 3 z)
  SP.hashAlloc one (sealed.getD 0 z) (sealed.getD 1 z) (sealed.getD 2 z) (sealed.getD 3 z)

/-! ## 6. The book -/

def openSrc : SemSrc := SemM.regionC rOpen "sbpf_open" 1 4 openProg
def sparseDecodeSrc : SemSrc := SemM.regionC rDecode "sbpf_sparse_decode" 1 8 sparseDecodeProg
def sparseCallSrc : SemSrc := src rCall "sbpf_sparse_call" (callProgOf entryCellW)

/-- `callBook` with the entry, the touched words, the records' chain, the decoder and the call region of this file, and the
opened nodes. -/
def sparseCallBook : SemBook :=
  { name := "sbpf_zk_exec_sparse"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [ sparseEntrySrc, src rAlu "sbpf_alu" aluProg, src rShift "sbpf_shift" shiftProg,
              sparseCallSrc, src rMul "sbpf_mul" mulProg, src rMem "sbpf_mem" memProg,
              touchedSrc, tapeHashSrc, src rBranch "sbpf_branch" branchProg, sparseDecodeSrc,
              SemM.regionC rOpTab "sbpf_op_table" 1 1 opTabProg,
              src rDiv "sbpf_div" divProg, src rEndian "sbpf_endian" endianProg,
              src rMemSplit "sbpf_mem_split" memSplitProg, src rRodata "sbpf_rodata" rodataProg ] ++
            sysSrcs ++ recSrcs ++ [openSrc] }

/-- No region of the book is read by position. -/
theorem sparseCallBook_noLook : sparseCallBook.srcs.all (fun s => s.ops.all PanZk.Zkvm.SemBookLookFree.sopNoLook) = true := by
  decide +kernel

theorem sparseCallBook_chainedRegions : chainedRegions sparseCallBook = [] :=
  (PanZk.Zkvm.SemBookLookFree.chainedRegions_nil_of_noLook sparseCallBook sparseCallBook_noLook).1

/-- Write `sbpf_zk_exec_sparse.sembook`. -/
def emitSparse (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  for r in sparseCallBook.regions do
    IO.println s!"sbpf_zk_exec_sparse R_{r.src.regionId} ({r.src.name}): words={r.circuit.numWords} andRows={r.circuit.andRows.length} muls={r.circuit.mulRows.length} effects={r.effects.length}"
  let bytes := encodeSemBook sparseCallBook
  let path := s!"{outDir}/sbpf_zk_exec_sparse.sembook"
  IO.FS.writeBinFile path bytes
  let digest := String.join ((PanZk.Zkvm.SemVmBookDigest.bookDigest sparseCallBook).map PanZk.Zkvm.SemVmBookDigest.hexByte)
  IO.println s!"EMITTED {path} (bytes={bytes.size}, digest={digest})"

end PanZk.Zkvm.SbpfSparse

#assert_std_axioms PanZk.Zkvm.SbpfSparse.sparseCallBook_chainedRegions
