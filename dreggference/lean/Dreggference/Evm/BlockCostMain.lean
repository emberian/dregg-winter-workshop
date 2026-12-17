-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxKeys
import Dsig.Cost.Circuit

/-!
# `evm-block-cost`: a recorded block's cost, from the frames' path templates

`evm-block-cost <recording dir> [<AND row ns> [<plain transfer AND rows> <plain transfer Keccak-f>]]`
replays the recorded block with Jaune and, for every transaction that runs code, computes every
code-running frame's key (`TxKeys.keyFrame`: shape, `pathKey`, its circuit), counting the distinct
templates (code hash and shape) and their reuse, and sums the rows of every frame instance. It
prints one line per transaction (frames, templates, words, AND rows, multiplication rows, Keccak-f,
public words, gas) and one table by part: the execution (the frames' circuits), the transactions'
envelopes and the plain transfers (both at the size of the plain-transfer circuit
`TxPlainCircuit.plain_root`, measured by `emit-evm-plain`: 10,896 to 11,193 AND rows and 180 to 184
Keccak-f calls each, with its own trie openings), the block's state access opened once
(`evm-block-access`: 48,825 Keccak-f for the touched nodes before and after, 2,434 for the key
derivations), and the signature recoveries (one per transaction, one per `ecrecover` call). With
prices it adds a time estimate, labelled as one: Keccak-f 29 us per permutation (the Keccak
coprocessor on hbox, 16 threads), a 64x64 multiplication row 23 us plus 70 ms per distinct row
shape per proof, and the AND row price given on the command line (nanoseconds per row).
-/

namespace Dreggference.Evm.BlockCost
open Jaune Recording Sym Census TxKeys

/-- One distinct template: its circuit's size and its instances. -/
structure Tpl where
  code : String
  words : Nat
  ands : Nat
  muls : Nat
  pubs : Nat
  perms : Nat
  count : Nat
  gas : Nat
  terms : Nat

/-- A table row by part. -/
structure Part where
  name : String
  ands : Nat := 0
  muls : Nat := 0
  perms : Nat := 0
  pubs : Nat := 0
  recov : Nat := 0

def pad (w : Nat) (s : String) : String := String.mk (List.replicate (w - s.length) ' ') ++ s

def fmt (n : Nat) : String :=
  if n < 1000 then toString n
  else
    let r := toString (n % 1000)
    fmt (n / 1000) ++ "," ++ String.mk (List.replicate (3 - r.length) '0') ++ r
decreasing_by omega

def run (dir : System.FilePath) (andUs : Option Float) (plainAnd plainPerms : Nat) : IO UInt32 := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let feats := features r.fork
  let tpls ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap (Nat × UInt64) Tpl)
  let sums ← IO.mkRef ({} : Sums)
  let counts ← IO.mkRef ((0, 0, 0, 0, 0, 0) : Nat × Nat × Nat × Nat × Nat × Nat)
  let pre ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap String Nat)
  let failed ← IO.mkRef (#[] : Array String)
  -- shapes with guarded literals and charges erased (`Census.treeKey true`), keyed with the code
  let shapes ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap UInt64 (String × Nat × Nat × Nat))
  IO.println s!"block {r.number}: tx | frames | templates new | words | AND | MUL | Keccak-f | public | gas"
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc))
    fun (t : TxRun) (acc : Acc) => do
      if t.rejected.isSome then return ()
      let codeFrames := if acc.frames.any (fun fr => fr.ranCode && fr.ctx.code.size != 0) then
        acc.frames.filter fun fr => fr.ranCode else #[]
      for fr in acc.frames do
        if !fr.ranCode then
          if let some n := precompileName fr.codeAddress then
            pre.modify fun m => m.insert n (m.getD n 0 + 1)
      let (nTx, nPlain, nOther, nFrames, nTpl, nFail) ← counts.get
      if codeFrames.isEmpty then
        let isPlain := match acc.frames[0]? with
          | some fr => fr.ctx.calldata.isEmpty
          | none => false
        counts.set (nTx, nPlain + (if isPlain then 1 else 0), nOther + (if isPlain then 0 else 1),
          nFrames, nTpl, nFail)
        return ()
      let mut tx : Sums := {}
      let mut fresh := 0
      let mut fails := 0
      for fr in codeFrames do
        let k ← keyFrame feats fr false
        if k.plan.isNone then
          fails := fails + 1
          failed.modify (·.push s!"tx {t.index} frame {fr.frame} {addrHex fr.codeAddress}")
          continue
        tx := tx.add k
        if let some p := k.plan then
          let sk := mixHash (hash k.codeHash) (treeKey true 7 p.tree)
          shapes.modify fun m => match m[sk]? with
            | some (a, rows, c, g) => m.insert sk (a, rows, c + 1, g + k.gas)
            | none => m.insert sk (addrHex fr.codeAddress, k.andRows + k.mulRows, 1, k.gas)
        let key := (k.codeHash, hash k.shape)
        let m ← tpls.get
        match m[key]? with
        | some tp => tpls.set (m.insert key { tp with count := tp.count + 1, gas := tp.gas + k.gas })
        | none =>
          fresh := fresh + 1
          tpls.set (m.insert key ⟨addrHex fr.codeAddress, k.numWords, k.andRows, k.mulRows,
            k.pubWords, k.perms, 1, k.gas, k.terms⟩)
      sums.modify fun s =>
        { numWords := s.numWords + tx.numWords
          andRows := s.andRows + tx.andRows
          mulRows := s.mulRows + tx.mulRows
          pubWords := s.pubWords + tx.pubWords
          perms := s.perms + tx.perms
          gas := s.gas + tx.gas
          instrs := s.instrs + tx.instrs
          shapeWords := s.shapeWords + tx.shapeWords }
      counts.set (nTx + 1, nPlain, nOther, nFrames + codeFrames.size, nTpl + fresh, nFail + fails)
      IO.println s!"{t.index}\t{codeFrames.size}\t{fresh}\t{tx.numWords}\t{tx.andRows}\t{tx.mulRows}\t\
        {tx.perms}\t{tx.pubWords}\t{tx.gas}"
      (← IO.getStdout).flush
  if let some path ← IO.getEnv "EVM_TEMPLATES" then
    let lines := (← shapes.get).toList.map fun (sk, (a, rows, c, g)) => s!"{sk}\t{a}\t{rows}\t{c}\t{g}"
    IO.FS.writeFile path ("\n".intercalate lines ++ "\n")
    IO.println s!"wrote {lines.length} erased-shape templates to {path}"
  let s ← sums.get
  let (nTx, nPlain, nOther, nFrames, nTpl, nFail) ← counts.get
  let m ← tpls.get
  let tl := m.toList.map (·.2)
  let reused := tl.filter (·.count > 1)
  let instReused := reused.foldl (fun a t => a + t.count) 0
  let gasReused := reused.foldl (fun a t => a + t.gas) 0
  let tplAnd := tl.foldl (fun a t => a + t.ands) 0
  let tplMul := tl.foldl (fun a t => a + t.muls) 0
  let pm ← pre.get
  let ecrec := pm.getD "ecrecover" 0
  IO.println ""
  IO.println s!"code-running transactions {nTx}, plain transfers {nPlain}, other without code {nOther}"
  IO.println s!"code-running frames {nFrames} ({nFail} without a plan), distinct templates {nTpl}; \
    {reused.length} templates recur, covering {instReused} frame instances and {fmt gasReused} of \
    {fmt s.gas} instruction gas; one circuit per template: {fmt tplAnd} AND rows, {fmt tplMul} \
    multiplication rows in all"
  IO.println s!"precompile calls: {pm.toList}"
  for f in (← failed.get).toList.take 20 do IO.println s!"  no plan: {f}"
  let envAnd := nTx * plainAnd
  let envPerms := nTx * plainPerms
  let parts : List Part := [
    { name := "execution (frame instances)"
      ands := s.andRows
      muls := s.mulRows
      perms := s.perms
      pubs := s.pubWords },
    { name := s!"envelopes ({nTx}, plain-transfer size)"
      ands := envAnd
      perms := envPerms },
    { name := s!"plain transfers ({nPlain + nOther})"
      ands := (nPlain + nOther) * plainAnd
      perms := (nPlain + nOther) * plainPerms },
    { name := "block state access (once)"
      perms := 48825 + 2434 },
    { name := "signature recoveries"
      recov := nTx + nPlain + nOther + ecrec } ]
  let tot : Part := parts.foldl (fun a p =>
    { name := a.name
      ands := a.ands + p.ands
      muls := a.muls + p.muls
      perms := a.perms + p.perms
      pubs := a.pubs + p.pubs
      recov := a.recov + p.recov }) { name := "total" }
  IO.println ""
  IO.println s!"{pad 40 "part"} | {pad 12 "AND rows"} | {pad 10 "MUL rows"} | {pad 9 "Keccak-f"} | {pad 9 "public"} | {pad 6 "recov"}"
  for p in parts ++ [tot] do
    IO.println s!"{pad 40 p.name} | {pad 12 (fmt p.ands)} | {pad 10 (fmt p.muls)} | {pad 9 (fmt p.perms)} | {pad 9 (fmt p.pubs)} | {pad 6 (fmt p.recov)}"
  IO.println "(the execution's Keccak-f are inside its AND rows, about 683 rows each; the other parts' are coprocessor calls)"
  -- The block as one flat batch: each distinct template a member whose instances are its lanes,
  -- priced by the cost model (`Dsig.Cost.Circuit`, `circuitIr`: one persvati core).
  let shapes : List Dsig.Cost.Circuit.Shape := tl.map fun t =>
    { lanes := t.count, words := t.words, rows := t.ands, terms := t.terms,
      verifierTerms := t.terms, mulRows := t.muls }
  let P := Dsig.Cost.Circuit.circuitIr
  let proverPs := (shapes.map (Dsig.Cost.Circuit.proverPs P)).sum
  let verifierPs := (shapes.map (Dsig.Cost.Circuit.verifierPs P)).sum
  let bits := (shapes.map Dsig.Cost.Circuit.Shape.committedBits).sum
  let lanes := (shapes.map (·.lanes)).sum
  let words := (tl.map fun t => t.words * t.count).sum
  let vTerms := (shapes.map (·.verifierTerms)).sum
  IO.println ""
  IO.println s!"flat batch (execution): {tl.length} members, {lanes} lanes; words {fmt words}, \
    committed words at stride {fmt (bits / 64)}; AND rows {fmt s.andRows}, multiplication rows \
    {fmt s.mulRows}; distinct-template terms a verifier reads {fmt vTerms}"
  IO.println s!"  cost model ({P.calibration}): prover {proverPs / 1000000000} ms one core, \
    verifier circuit side {verifierPs / 1000000000} ms"
  let kUs : Float := 29.0
  let keccakS := (tot.perms - s.perms).toFloat * kUs / 1e6
  IO.println s!"  coprocessor Keccak-f {fmt (tot.perms - s.perms)} x {kUs} us (hbox, 16 threads) = {keccakS} s; \
    the execution's {fmt s.perms} Keccak-f are inside its AND rows; \
    envelopes and plain transfers at plain-transfer size are not in the cost-model figure; \
    the read/write table (about 6,200 entries, block-report) and {tot.recov} signature recoveries are not priced here"
  match andUs with
  | some a =>
    IO.println s!"  with the AND row price given ({a} us): envelopes and plain transfers \
      {(envAnd + (nPlain + nOther) * plainAnd).toFloat * a / 1e6} s"
  | none => pure ()
  return 0

/-- One erased-shape template as `EVM_TEMPLATES` writes it. -/
structure Rec where
  key : String
  code : String
  rows : Nat
  count : Nat
  gas : Nat

def readRecs (p : System.FilePath) : IO (Array Rec) := do
  let mut out := #[]
  for l in (← IO.FS.lines p) do
    match l.splitOn "\t" with
    | [k, a, r, c, g] => out := out.push ⟨k, a, r.toNat!, c.toNat!, g.toNat!⟩
    | _ => pure ()
  return out

/-- For each block after the first, how much of it appeared in an earlier block: templates, their
rows (each distinct template once, as a verifier reads it), their instances, the instance rows
and the instruction gas; and the first block's templates of at least `heavy` rows, with whether a
later block has them. -/
def compare (files : List String) (heavy : Nat) : IO UInt32 := do
  let mut seen : Std.HashSet String := {}
  let mut first : Array Rec := #[]
  let mut later : Std.HashSet String := {}
  for f in files, i in [0:files.length] do
    let rs ← readRecs f
    if i == 0 then first := rs
    else
      let old := rs.filter (seen.contains ·.key)
      let sum := fun (xs : Array Rec) (g : Rec → Nat) => xs.foldl (fun a r => a + g r) 0
      IO.println s!"{f}: templates {old.size}/{rs.size} seen before; template rows {fmt (sum old (·.rows))}/{fmt (sum rs (·.rows))}; \
        instances {sum old (·.count)}/{sum rs (·.count)}; instance rows {fmt (sum old fun r => r.rows * r.count)}/{fmt (sum rs fun r => r.rows * r.count)}; \
        gas {fmt (sum old (·.gas))}/{fmt (sum rs (·.gas))}"
      for r in rs do later := later.insert r.key
    for r in rs do seen := seen.insert r.key
  for r in (first.qsort (·.rows > ·.rows)).toList.takeWhile (·.rows ≥ heavy) do
    IO.println s!"  {files.headD ""} heavy template {r.code} {fmt r.rows} rows x{r.count}, gas {fmt r.gas}: \
      {if later.contains r.key then "seen again" else "not seen again"}"
  return 0

/-! ## Code and basic-block recurrence -/

/-- The basic blocks of a frame's run, as executed: a block starts at the frame's first
instruction, at every `JUMPDEST` and after every `JUMP` or `JUMPI`. Each instruction with the
program counter its block starts at. -/
def blockStarts (fr : FrameRec) : Array Nat := Id.run do
  let mut out : Array Nat := Array.mkEmpty fr.runs.size
  let mut start := 0
  let mut prevJump := true
  for r in fr.runs do
    let op := r.getOp
    let isDest := match op with | some (.jump .jumpdest) => true | _ => false
    if prevJump || isDest then start := r.pc
    out := out.push start
    prevJump := match op with | some (.jump .jump) | some (.jump .jumpi) => true | _ => false
  return out

/-- `--code`: per code hash and per (code hash, basic block) the instructions executed and their
gas, and per frame its distinct basic blocks, basic-block executions and the largest repeat count
of one block. Lines `C`, `B` and `F`, tab-separated. -/
def codeDump (dir : System.FilePath) (out : System.FilePath) : IO UInt32 := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let codes ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap Nat (Nat × Nat))
  let blocks ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap (Nat × Nat) (Nat × Nat))
  let frames ← IO.mkRef (#[] : Array String)
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc))
    fun (t : TxRun) (acc : Acc) => do
      for fr in acc.frames do
        if !fr.ranCode || fr.ctx.code.size == 0 then continue
        let h := keccakNat fr.ctx.code
        let gas := fr.instrGas
        let starts := blockStarts fr
        let mut cnt : Std.HashMap Nat Nat := {}
        let mut execs := 0
        let mut bm ← blocks.get
        for i in [0:starts.size] do
          let st := starts[i]!
          let g := gas.getD i 0
          let (a, b) := bm.getD (h, st) (0, 0)
          bm := bm.insert (h, st) (a + 1, b + g)
          if (fr.runs[i]?.map (·.pc)) == some st then
            cnt := cnt.insert st (cnt.getD st 0 + 1)
            execs := execs + 1
        blocks.set bm
        let fg := gas.foldl (· + ·) 0
        codes.modify fun m => let (a, b) := m.getD h (0, 0); m.insert h (a + fr.runs.size, b + fg)
        let mx := cnt.fold (fun a _ v => max a v) 0
        frames.modify (·.push s!"F\t{addrHex fr.codeAddress}\t{t.index}:{fr.frame}\t{fr.runs.size}\t{cnt.size}\t{execs}\t{mx}\t{fg}")
  let mut lines : Array String := #[]
  for (h, (a, b)) in (← codes.get).toList do lines := lines.push s!"C\t{h}\t{a}\t{b}"
  for ((h, st), (a, b)) in (← blocks.get).toList do lines := lines.push s!"B\t{h}:{st}\t{a}\t{b}"
  lines := lines ++ (← frames.get)
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
  IO.println s!"wrote {lines.size} lines to {out}"
  return 0

/-- `--code-compare`: for each later dump, the share of instructions and gas in code hashes and in
(code hash, basic block) pairs some earlier dump has; and the frames whose code address is in
`heavy`, or the eight heaviest by gas, with their basic-block counts. -/
def codeCompare (files : List String) (heavy : List String) : IO UInt32 := do
  let mut seenC : Std.HashSet String := {}
  let mut seenB : Std.HashSet String := {}
  for f in files, i in [0:files.length] do
    let ls := (← IO.FS.lines f).map (·.splitOn "\t")
    if i > 0 then
      let mut ci := 0; let mut cg := 0; let mut ti := 0; let mut tg := 0
      let mut bi := 0; let mut bg := 0
      for l in ls do
        match l with
        | ["C", k, a, b] =>
          ti := ti + a.toNat!; tg := tg + b.toNat!
          if seenC.contains k then ci := ci + a.toNat!; cg := cg + b.toNat!
        | ["B", k, a, b] =>
          if seenB.contains k then bi := bi + a.toNat!; bg := bg + b.toNat!
        | _ => pure ()
      IO.println s!"{f}: code seen before: instructions {fmt ci}/{fmt ti}, gas {fmt cg}/{fmt tg}; \
        basic blocks seen before: instructions {fmt bi}/{fmt ti}, gas {fmt bg}/{fmt tg}"
    for l in ls do
      match l with
      | ["C", k, _, _] => seenC := seenC.insert k
      | ["B", k, _, _] => seenB := seenB.insert k
      | _ => pure ()
    let fs := (ls.filterMap fun l => match l with
      | ["F", a, id, n, d, e, m, g] => some (a, id, n.toNat!, d.toNat!, e.toNat!, m.toNat!, g.toNat!)
      | _ => none)
    let top := (fs.qsort fun x y => x.2.2.2.2.2.2 > y.2.2.2.2.2.2).toList.take 8
    let pick := fs.toList.filter fun x => heavy.any fun h => x.1.startsWith h
    for (a, id, n, d, e, m, g) in (pick ++ top).eraseDups do
      IO.println s!"  {a} tx:frame {id}: instructions {fmt n}, gas {fmt g}, distinct basic blocks {d}, \
        basic-block executions {fmt e}, largest repeat {fmt m}"
  return 0

end Dreggference.Evm.BlockCost

def main (args : List String) : IO UInt32 := do
  match args with
  | "--compare" :: files => Dreggference.Evm.BlockCost.compare files 20000
  | ["--code", dir, out] => Dreggference.Evm.BlockCost.codeDump dir out
  | "--code-compare" :: rest =>
    let (heavy, files) := rest.partition (·.startsWith "0x")
    Dreggference.Evm.BlockCost.codeCompare files heavy
  | [dir] => Dreggference.Evm.BlockCost.run dir none 11000 182
  | [dir, a] => Dreggference.Evm.BlockCost.run dir (a.toNat?.map (·.toFloat / 1000.0)) 11000 182
  | [dir, a, pa, pk] =>
    Dreggference.Evm.BlockCost.run dir (a.toNat?.map (·.toFloat / 1000.0)) pa.toNat! pk.toNat!
  | _ => IO.eprintln "usage: evm-block-cost <recording dir> [<AND row ns> [<plain AND rows> <plain Keccak-f>]]"; return 2
