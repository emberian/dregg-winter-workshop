-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Build

/-!
# Other programs for the same compiler

A round of a sum-check over `2^61 - 1`, a product of the last proof's field, the accounts of a vault, and two that need
what a fixed layout cannot say: a list of transfers of any length with a loop over it, and a table.
-/

namespace SolanaLift.Surface.Kernels
open SolanaLift.Surface

set_option autoImplicit false

abbrev p61 : E := 0x1fffffffffffffff

/-- `(x * y + c) % (2^61 - 1)` for reduced operands, as `2^61 = 1` there. -/
def mulAdd61 (x y c : E) : Build E := do
  let xh ← val (x / 0x80000000); let xl ← val (x % 0x80000000)
  let yh ← val (y / 0x80000000); let yl ← val (y % 0x80000000)
  let m ← val (xh * yl + xl * yh)
  val ((2 * (xh * yh) + m / 0x40000000 + m % 0x40000000 * 0x80000000 + xl * yl + c) % p61)

/-- The cubic `c0 .. c3` at 0 and 1 sums to the claim; writes its value at `r`. -/
def round61 : Program := program do
  let c ← accounts [{ size := some 8, writable := true, owned := true }] (some 48)
  let some acc := c.accounts[0]? | reject
  let x (i : Nat) : E := c.data.u64 (8 * i)
  for i in [0, 1, 2, 3, 4] do require (x i <. p61)
  require ((x 0 + x 0 + x 1 + x 2 + x 3) % p61 =. x 5)
  let r := x 4
  acc.data.put 0 (← mulAdd61 (← mulAdd61 (← mulAdd61 (x 3) r (x 2)) r (x 1)) r (x 0))
  accept

abbrev pBear : E := 2013265921

/-- The product in `F_p[X]/(X^6 - 31)`, `p = 15 * 2^27 + 1`. -/
def mul6 : Program := program do
  let c ← accounts [{ size := some 48, writable := true, owned := true }] (some 96)
  let some acc := c.accounts[0]? | reject
  let a (i : Nat) : E := c.data.u64 (8 * i)
  let b (i : Nat) : E := c.data.u64 (48 + 8 * i)
  for i in List.range 6 do require (a i <. pBear); require (b i <. pBear)
  -- At most four products, or three and a remainder, are a word.
  let sum (start : List E) (l : List (Nat × Nat)) : E := Id.run do
    let mut s := start
    let mut n := start.length
    for (i, j) in l do
      if n = 4 then s := [(s.tail.foldl (· + ·) (s.headD 0)) % pBear]; n := 1
      s := s ++ [a i * b j]; n := n + 1
    return s.tail.foldl (· + ·) (s.headD 0)
  for k in List.range 6 do
    let high := (List.range 6).filterMap fun i => if k + 6 - i < 6 then some (i, k + 6 - i) else none
    let low := (List.range (k + 1)).map fun i => (i, k - i)
    acc.data.put (8 * k) (sum (if high.isEmpty then [] else [31 * (sum [] high % pBear)]) low % pBear)
  accept

/-- Deposits, exits, and what a batch takes, on `inbox deposited taken exited reclaimed frozen`. -/
def books : Program := program do
  let c ← accounts [{ size := some 48, writable := true, owned := true }] (some 16)
  let some v := c.accounts[0]? | reject
  let inbox := v.data.u64 0; let deposited := v.data.u64 8; let taken := v.data.u64 16
  let exited := v.data.u64 24; let reclaimed := v.data.u64 32; let frozen := v.data.u64 40
  let n := c.data.u64 8
  require (n >. 0) 101
  choose (c.data.u64 0) [
    (1, do require (frozen =. 0) 100; v.data.put 0 (inbox + 1); v.data.put 8 (deposited + n)),
    (2, do let x ← val (exited + n); require (x ≤. taken) 101; v.data.put 24 x),
    (3, do require (frozen =. 0) 100; let x ← val (taken + n); require (x ≤. deposited) 101; v.data.put 16 x),
    (4, do require (frozen =. 1) 100; let x ← val (reclaimed + n); require (x ≤. deposited - taken) 101; v.data.put 32 x)]
  accept

/-- Any number of accounts of the program, each with a balance at the start of its data, and a payment to each: the
instruction data is a word for each account, and the total goes from the first account's balance. The account's sizes
are not known, so each is found from the one before it. -/
def payAll : Program := program do
  let n ← val (Place.u64 ⟨vIn, 0⟩)
  require (n ≥. 1); require (n ≤. 64)
  let first ← val (Place.addr ⟨vIn, 8⟩)
  -- The end of the accounts.
  let p ← var first
  let i ← var 0
  loop (i <. n) do
    let a : Place := ⟨p.x, 0⟩
    require (a.u8 =. 0xff) 2
    require (a.u8 2 ≠. 0) 3
    let len ← val (a.u64 80)
    require (len ≥. 8) 4; require (len ≤. 10485760) 4
    p.set ((a.addr (88 + spare + 8 + 7) +% len) &&& 0xfffffffffffffff8)
    i.set (i + 1)
  let ix : Place := ⟨p.x, 0⟩
  require (ix.u64 =. n * 8) 5
  let id : Place := ⟨(← var (ix.addr 8 +% n * 8)).x, 0⟩
  let q ← var first
  let w ← var (ix.addr 8)
  let total ← var 0
  i.set 0
  loop (i <. n) do
    let a : Place := ⟨q.x, 0⟩
    for o in [0, 8, 16, 24] do require (a.u64 (40 + o) =. id.u64 o) 6
    let x ← val (Place.u64 ⟨w.x, 0⟩)
    a.put 88 (a.u64 88 + x)
    total.set (total + x)
    q.set ((a.addr (88 + spare + 8 + 7) +% a.u64 80) &&& 0xfffffffffffffff8)
    w.set (w + 8)
    i.set (i + 1)
  let a : Place := ⟨(← var first).x, 0⟩
  a.put 88 (a.u64 88 - total)
  accept

end SolanaLift.Surface.Kernels
