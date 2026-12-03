import Std.Data.HashMap
import Dsig.Emit.RealCryptoDescriptors

/-!
# Falsifiers of the `sha256_compress` descriptor

An executable witness generator for `sha256CompressDescriptor` and evaluated checks
(`#guard`, so run by the evaluator and not by the kernel) on the block `"abc"`:

* the honest witness satisfies the descriptor, and its public `hout` is the FIPS digest;
* three tampered witnesses, each consistent with everything except one constraint family, are
  rejected by the descriptor and accepted by the descriptor with that family removed, and each
  carries a public `hout` that is not the compression of its block: the `round_a` and `round_e`
  gates (a round row that pushes a wrong `a` or `e`),
  the `sched` gate (a schedule word that breaks the recurrence), the `sha_sched` bus (a `wm7`
  that is not the word seven rows back), the `sha_state` bus (working variables that do not
  continue the previous row).
-/

namespace Dsig.Emit.RealCrypto.Falsifiers

open Dsig.Ir Dsig.Piop

set_option autoImplicit false

/-- Deviations from the honest trace: a rewrite of the working variables entering row `t`, of
the schedule word of row `t`, and of the `wm7` column of row `t`. -/
structure Tamper where
  state : Nat → Vector UInt32 8 → Vector UInt32 8 := fun _ s => s
  w : Nat → UInt32 → UInt32 := fun _ x => x
  wm7 : Nat → UInt32 → UInt32 := fun _ x => x
  /-- A rewrite of the working variables a round row pushes, before `state` sees them. -/
  next : Nat → Vector UInt32 8 → Vector UInt32 8 := fun _ s => s

structure Row where
  s : Vector UInt32 8
  w : UInt32
  wm2 : UInt32
  wm7 : UInt32
  wm15 : UInt32
  wm16 : UInt32
  /-- The working variables this row pushes. -/
  nxt : Vector UInt32 8

/-- Rows `0 .. 63` and the working variables entering row `64`. Every row satisfies its own
gates; the tampers only break what links rows. -/
def buildRows (hin : Vector UInt32 8) (m : Vector UInt32 16) (tp : Tamper) :
    Array Row × Vector UInt32 8 := Id.run do
  let mut rows : Array Row := #[]
  let mut s := tp.state 0 hin
  for t in [0:64] do
    let back := fun (k : Nat) => if 16 ≤ t then (rows[t - k]?.map (·.w)).getD 0 else 0
    let wm2 := back 2
    let wm7 := if 16 ≤ t then tp.wm7 t (back 7) else 0
    let wm15 := back 15
    let wm16 := back 16
    let w := if h : t < 16 then m[t] else tp.w t (smallSigma1 wm2 + wm7 + smallSigma0 wm15 + wm16)
    let nxt := tp.next t (roundStep s (UInt32.ofNat (shaK.getD t 0)) w)
    rows := rows.push { s, w, wm2, wm7, wm15, wm16, nxt }
    s := tp.state (t + 1) nxt
  return (rows, s)

def bitOf (x : UInt32) (j : Nat) : Nat := (x.toNat >>> j) % 2

/-- All columns of the table, `128` entries each. -/
def columns (hin : Vector UInt32 8) (m : Vector UInt32 16) (tp : Tamper) :
    Std.HashMap String (Array Nat) × Vector UInt32 8 := Id.run do
  let (rows, s64) := buildRows hin m tp
  let hout : Vector UInt32 8 := Vector.ofFn fun i => hin[i] + s64[i]
  let stateAt := fun (r : Nat) => if r = 64 then s64 else (rows[r]?.map (·.s)).getD (Vector.replicate 8 0)
  let live := fun (r : Nat) => decide (r ≤ 64)
  let col := fun (f : Nat → Nat) => (Array.range 128).map f
  let mut cols : Std.HashMap String (Array Nat) := {}
  let wordCols : List (String × (Nat → UInt32)) := [
    ("a", fun r => if live r then (stateAt r)[0] else 0),
    ("b", fun r => if live r then (stateAt r)[1] else 0),
    ("c", fun r => if live r then (stateAt r)[2] else 0),
    ("e", fun r => if live r then (stateAt r)[4] else 0),
    ("f", fun r => if live r then (stateAt r)[5] else 0),
    ("g", fun r => if live r then (stateAt r)[6] else 0),
    ("w", fun r => (rows[r]?.map (·.w)).getD 0),
    ("wm2", fun r => (rows[r]?.map (·.wm2)).getD 0),
    ("wm15", fun r => (rows[r]?.map (·.wm15)).getD 0)]
  for (name, f) in wordCols do
    for j in [0:32] do
      cols := cols.insert (bitCol name j) (col fun r => bitOf (f r) j)
  let next := fun (r : Nat) => match rows[r]? with
    | some row => row.nxt
    | none => Vector.replicate 8 0
  cols := cols.insert "d" (col fun r => if live r then (stateAt r)[3].toNat else 0)
  cols := cols.insert "h" (col fun r => if live r then (stateAt r)[7].toNat else 0)
  cols := cols.insert "wm7" (col fun r => ((rows[r]?.map Row.wm7).getD 0).toNat)
  cols := cols.insert "wm16" (col fun r => ((rows[r]?.map Row.wm16).getD 0).toNat)
  cols := cols.insert "anew" (col fun r => (next r)[0].toNat)
  cols := cols.insert "enew" (col fun r => (next r)[4].toNat)
  let t1 := fun (r : Nat) => match rows[r]? with
    | some row => row.s[7].toNat + (bigSigma1 row.s[4]).toNat + (chF row.s[4] row.s[5] row.s[6]).toNat +
        shaK.getD r 0 + row.w.toNat
    | none => 0
  let ce := fun (r : Nat) => match rows[r]? with
    | some row => (row.s[3].toNat + t1 r) >>> 32
    | none => 0
  let ca := fun (r : Nat) => match rows[r]? with
    | some row => (t1 r + (bigSigma0 row.s[0]).toNat + (majF row.s[0] row.s[1] row.s[2]).toNat) >>> 32
    | none => 0
  let cw := fun (r : Nat) => match rows[r]? with
    | some row => ((smallSigma1 row.wm2).toNat + row.wm7.toNat + (smallSigma0 row.wm15).toNat +
        row.wm16.toNat) >>> 32
    | none => 0
  for j in [0:3] do
    cols := cols.insert (bitCol "ce" j) (col fun r => (ce r >>> j) % 2)
    cols := cols.insert (bitCol "ca" j) (col fun r => (ca r >>> j) % 2)
  for j in [0:2] do
    cols := cols.insert (bitCol "cw" j) (col fun r => (cw r >>> j) % 2)
  for i in [0:8] do
    cols := cols.insert (bitCol "cf" i) (col fun r =>
      if r = 64 then ((hin.toArray[i]?.getD 0).toNat + (s64.toArray[i]?.getD 0).toNat) >>> 32 else 0)
    cols := cols.insert s!"hin{i}" (col fun r => if r = 64 then (hin.toArray[i]?.getD 0).toNat else 0)
    cols := cols.insert s!"hout{i}" (col fun r => if r = 64 then (hout.toArray[i]?.getD 0).toNat else 0)
  return (cols, hout)

/-- The assignment (used for both the public and the committed columns) and its public `hout`. -/
def assignment (hin : Vector UInt32 8) (m : Vector UInt32 16) (tp : Tamper) :
    TableAssignment × Vector UInt32 8 :=
  let (cols, hout) := columns hin m tp
  (fun _ c r => Fp61.ofNat (((cols.get? c).bind (·[r]?)).getD 0), hout)

def accepts (d : CanonicalDescriptor) (a : TableAssignment) : Bool := checkSatBool d a a

def withoutGate (name : String) : CanonicalDescriptor :=
  { sha256CompressDescriptor with
    polyGates := sha256CompressDescriptor.polyGates.filter (·.name != name) }

def withoutBus (name : String) : CanonicalDescriptor :=
  { sha256CompressDescriptor with
    linmemBuses := sha256CompressDescriptor.linmemBuses.filter (·.name != name) }

def flipLow (x : UInt32) : UInt32 := x ^^^ 1

/-- The honest witness. -/
def honest := assignment shaH0 abcBlock {}

#guard accepts sha256CompressDescriptor honest.1
#guard honest.2 == sha256Compress shaH0 abcBlock
#guard honest.2 ==
  #v[0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad]

/-- Row 20's schedule word has its low bit flipped; later rows continue from the flipped word. -/
def badSchedWord := assignment shaH0 abcBlock { w := fun t x => if t = 20 then flipLow x else x }

#guard !accepts sha256CompressDescriptor badSchedWord.1
#guard accepts (withoutGate "sched") badSchedWord.1
#guard badSchedWord.2 != sha256Compress shaH0 abcBlock

/-- Row 20 uses a `wm7` that is not the word of row 13, and a schedule word consistent with it. -/
def badSchedPop := assignment shaH0 abcBlock { wm7 := fun t x => if t = 20 then flipLow x else x }

#guard !accepts sha256CompressDescriptor badSchedPop.1
#guard accepts (withoutBus "sha_sched") badSchedPop.1
#guard badSchedPop.2 != sha256Compress shaH0 abcBlock

/-- Row 10 starts from working variables that are not the ones row 9 produced. -/
def badChain := assignment shaH0 abcBlock
  { state := fun t s => if t = 10 then s.set 0 (flipLow s[0]) else s }

#guard !accepts sha256CompressDescriptor badChain.1
#guard accepts (withoutBus "sha_state") badChain.1
#guard badChain.2 != sha256Compress shaH0 abcBlock

/-- Row 30 pushes an `a` that is not `T1 + T2`; everything after continues from it, so the
buses and every other gate hold. -/
def badRoundA := assignment shaH0 abcBlock
  { next := fun t s => if t = 30 then s.set 0 (flipLow s[0]) else s }

#guard !accepts sha256CompressDescriptor badRoundA.1
#guard accepts (withoutGate "round_a") badRoundA.1
#guard badRoundA.2 != sha256Compress shaH0 abcBlock

/-- Row 30 pushes `e + 1` and `a + 1`: `e` is not `d + T1`, and `a` moves with it, since
`round_a` reads `enew + 2^32 ce` as the unreduced `d + T1`. Only `round_e` sees it. (Neither
word wraps on this block, so the carries stay the honest ones.) -/
def badRoundE := assignment shaH0 abcBlock
  { next := fun t s => if t = 30 then (s.set 4 (s[4] + 1)).set 0 (s[0] + 1) else s }

#guard !accepts sha256CompressDescriptor badRoundE.1
#guard accepts (withoutGate "round_e") badRoundE.1
#guard badRoundE.2 != sha256Compress shaH0 abcBlock

end Dsig.Emit.RealCrypto.Falsifiers
