-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.TxKeys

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
  let s := toString n
  let cs := s.toList.reverse
  let rec go : List Char → Nat → List Char
    | [], _ => []
    | c :: cs, i => (if i > 0 && i % 3 == 0 then [c, ','] else [c]) ++ go cs (i + 1)
  String.mk (go cs 0).reverse

def run (dir : System.FilePath) (andUs : Option Float) (plainAnd plainPerms : Nat) : IO UInt32 := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let feats := features r.fork
  let tpls ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap (Nat × UInt64) Tpl)
  let sums ← IO.mkRef ({} : Sums)
  let counts ← IO.mkRef ((0, 0, 0, 0, 0, 0) : Nat × Nat × Nat × Nat × Nat × Nat)
  let pre ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap String Nat)
  let failed ← IO.mkRef (#[] : Array String)
  IO.println s!"block {r.number}: tx | frames | templates new | words | AND | MUL | Keccak-f | public | gas"
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc))
    fun (t : TxRun) (acc : Acc) => do
      if t.rejected.isSome then return ()
      let codeFrames := acc.frames.filter fun fr => fr.ranCode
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
        let key := (k.codeHash, hash k.shape)
        let m ← tpls.get
        match m[key]? with
        | some tp => tpls.set (m.insert key { tp with count := tp.count + 1, gas := tp.gas + k.gas })
        | none =>
          fresh := fresh + 1
          tpls.set (m.insert key ⟨addrHex fr.codeAddress, k.numWords, k.andRows, k.mulRows,
            k.pubWords, k.perms, 1, k.gas⟩)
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
  -- an estimate, from the prices measured today
  let kUs : Float := 29.0
  let mUs : Float := 23.0
  let execKeccakAnd := s.perms * 683
  let keccakS := (tot.perms - s.perms).toFloat * kUs / 1e6
  let mulS := tot.muls.toFloat * mUs / 1e6 + 0.070
  IO.println s!"estimate (not a measurement): coprocessor Keccak-f {fmt (tot.perms - s.perms)} x {kUs} us = {keccakS} s; \
    multiplication rows {fmt tot.muls} x {mUs} us + 70 ms (one row shape) = {mulS} s"
  match andUs with
  | some a =>
    let andS := tot.ands.toFloat * a / 1e6
    IO.println s!"  AND rows {fmt tot.ands} (of them {fmt execKeccakAnd} the execution's Keccak) x {a} us = {andS} s; \
      total {keccakS + mulS + andS} s, before signature recoveries ({tot.recov}, price not measured here)"
    IO.println s!"  per code-running transaction (mean): {(keccakS + mulS + andS) / (nTx + nPlain + nOther).toFloat} s"
  | none => IO.println "  AND row price not given: pass it as the second argument (us per row)"
  return 0

end Dreggference.Evm.BlockCost

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] => Dreggference.Evm.BlockCost.run dir none 11000 182
  | [dir, a] => Dreggference.Evm.BlockCost.run dir (a.toNat?.map (·.toFloat / 1000.0)) 11000 182
  | [dir, a, pa, pk] =>
    Dreggference.Evm.BlockCost.run dir (a.toNat?.map (·.toFloat / 1000.0)) pa.toNat! pk.toNat!
  | _ => IO.eprintln "usage: evm-block-cost <recording dir> [<AND row ns> [<plain AND rows> <plain Keccak-f>]]"; return 2
