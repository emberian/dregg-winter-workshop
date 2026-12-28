-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileDeferredFields
import PanZk.ZkLean.ShardedReceiver

/-! Read the statement and arena from each successful Rust deferral.
This is an interoperability test of the wallet, the three goals, the links
and the price. It does not supply the kernel row witnesses to checkAll. -/

open PanZk.Zkvm PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Agile
open PanZk.Zkvm.SolanaSquared.Agile.Dag (slots finalGoal sizeOfHead shardPtr)
open PanZk.Zkvm.SolanaSquared.Agile.Dag.Receiver
open PanZk.Zkvm.SolanaSquared.Contract (B comp nm)
open PanZk.Zkvm.SolanaSquared.Fold (dgS preAt instAt settledAt outsAt)
open PanZk.ZkLean.AgileVerifier
open PanZk.ZkLean.HolographicEnv.Shards (linked)

set_option autoImplicit false

private def requireMatch (what : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"Agile replay mismatch at {what}")

private def readWord (bs : ByteArray) (i : Nat) : Word :=
  leWord ((List.range 8).map fun j => bs[8 * i + j]!)

private def checkHead (m : Heap) (cells : Nat) (head : Word) (goal : Dg) (label : String) : IO Nat := do
  requireMatch label (head.toNat % 2 == 0 && head.toNat + 2 ≤ cells)
  let h := recAt m head
  let n := sizeOfHead m head
  requireMatch (label ++ " table") (n > 0 && n ≤ 64 && h.b.toNat == n &&
    h.a.toNat % 2 == 0 && h.a.toNat + 4 * n ≤ cells)
  let info := B m 6
  let pins := Agile.Dag.pins m head (B m 5) (B m 7) goal info.a info.b info.c
  for j in List.range n do
    let row := recAt m (shardPtr h.a (w64 j))
    let count := row.c.toNat
    requireMatch (label ++ " ports") (count ≤ 1024 && row.b.toNat + count ≤ cells)
    for k in List.range count do
      let p := (m (row.b + w64 k)).2
      requireMatch (label ++ " port") (p.toNat % 2 == 0 && p.toNat + 8 ≤ cells)
    requireMatch (label ++ " child pointer") (row.a.toNat + 5 ≤ cells)
    let off := (m (row.a + 4#64)).2
    requireMatch (label ++ " child length") (row.a.toNat + off.toNat + 10 ≤ cells)
    let st := Agile.Dag.statement m row.a
    requireMatch (label ++ " child name") (dgS (TransparentRun.heapStream m (Agile.Dag.outPtr m row.a)) 0 == B m 7)
    requireMatch (label ++ " fixed words") (Agile.Dag.fixed.all fun (i, w) => st i == w)
    requireMatch (label ++ " settled root") (dgS st settledAt == Agile.Dag.expected block m pins h.a (w64 j))
  requireMatch (label ++ " goal") (finalGoal m head == goal)
  requireMatch (label ++ " links") (linked [] ((List.range n).map (slots block m h.a)))
  return n

private def replay (which : String) (bs : ByteArray) : IO Unit := do
  -- One remaining bounty word, 36 statement words, the arena size in words, then the arena.
  requireMatch "header" (bs.size ≥ 38 * 8)
  let left := readWord bs 0
  let st := fun i => readWord bs (1+i)
  let n := (readWord bs 37).toNat
  requireMatch "arena length" (n ≥ 104 && n % 2 == 0 && bs.size == (38 + n) * 8)
  let m : Heap := fun p =>
    let i := 38 + 2 * p.toNat
    (readWord bs i, readWord bs (i+1))
  let im := if which == "direct" then directImpl else
    { treeImpl with code := .seq (.assert .tt) treeImpl.code }
  let pre := dgS st preAt
  let post := dgS st settledAt
  let gain := st (outsAt + 1)
  let who := B m 12
  let reward := prizeFor m im treeImpl
  requireMatch "entry" (st 0 == 19 && st 1 == 0 && st 2 == 0 && st 3 == 4294967296 &&
    st 9 < st 3 && st 10 == 0 &&
    (B m 1).d == 6 && (B m 4).b == 1 && B m 15 == B m 0)
  requireMatch "return pointer" ((st 8).toNat < n / 2)
  let (root, first) := m (st 8)
  requireMatch "returned commitment" (root.toNat % 2 == 0 && root.toNat + 2 ≤ n / 2 && recAt m root == post)
  let mut ptr := first
  for i in List.range 17 do
    requireMatch "output pointer" (ptr.toNat < n / 2)
    let (value, next) := m ptr
    requireMatch "returned output" (value == st (outsAt+i))
    ptr := next
  requireMatch "wallet" (B m 3 == identityName block wallet &&
    dgS st instAt == chain (comp block) (termBlocks m))
  requireMatch "old implementation pair" (pre == heldName block m im directImpl (B m 1).a)
  requireMatch "new commitment and debit" (checkAccount m wallet im directImpl treeImpl post gain left)
  requireMatch "price" (codeSteps treeImpl.code < codeSteps im.code && gain.toInt == -(reward : Int) &&
    left.toNat + reward == (B m 1).a.toNat && reward == (if which == "direct" then 400 else 300))
  requireMatch "public outputs" ((List.range 17).map (fun i => st (outsAt+i)) ==
    Agile.outs gain 0 (B m 8) (B m 9).a (B m 9).b (B m 10) (B m 11))
  let salt := chain (comp block) [⟨Agile.portTag, 0, 0, 0⟩, B m 10, B m 14, pre, post,
    ⟨(B m 9).a, gain, (B m 4).a, 0⟩]
  let parties := if (B m 17).c == 0 then [B m 10, who] else [who, B m 10]
  requireMatch "transaction" (B m 13 == salt && B m 8 == chain (comp block) (comp block salt Dg.zero :: parties))
  let heads := B m 19
  let a ← checkHead m (n / 2) heads.a (nm block (admitsE wallet treeImpl)) "admission"
  let p ← checkHead m (n / 2) heads.b
    (nm block (paretoE wallet directImpl treeImpl chainToTree (Contract.bitsAt 256 who))) "finder"
  let c ← checkHead m (n / 2) heads.c (nm block (migratesE toTree directImpl treeImpl)) "migration"
  requireMatch "changed finder" (finalGoal m heads.b != nm block
    (paretoE wallet directImpl treeImpl chainToTree (Contract.bitsAt 256 {who with d := who.d ^^^ 1})))
  requireMatch "changed debit" (!(checkAccount m wallet im directImpl treeImpl post (gain - 1) left))
  IO.println s!"Agile {which}: {a}/{p}/{c} shards, prize {reward}, bounty {left.toNat}, statement and account matched"

def main (args : List String) : IO Unit := do
  let [which] := args | throw (IO.userError "usage: agile-deferred-replay (direct|pending) < capture")
  requireMatch "case" (which == "direct" || which == "pending")
  let stdin ← IO.getStdin
  let mut bs := ByteArray.empty
  repeat
    let part ← stdin.read 65536
    if part.isEmpty then break
    requireMatch "upgrade room" (bs.size + part.size ≤ (38 + 10485760) * 8)
    bs := bs ++ part
  replay which bs
