-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Build

/-!
# Fourteen calculations of finance programs and of validators

The operations of Rootbit's public benchmark (`bench38/finance.root` of its tools), written in the surface language: a
sale's allocation and its claims, a constant-product pool's swaps, deposits and withdrawals, a bonding curve, dynamic
fees, vesting, balances, rent, compute budgets, rewards and block limits. One account of 48 bytes takes the result; the
instruction data is the operation and nine words.
-/

namespace SolanaLift.Surface.Finance14
open SolanaLift.Surface

set_option autoImplicit false

abbrev bps : E := 10000
abbrev nano : E := 1000000000
abbrev wad : E := 1000000000000000000

/-- `x ^ n` for a fraction `x` of `10 ^ 18`, each product rounded down. -/
def powWad (x n : E) : Build E := do
  let x ← var x
  let n ← var n
  let y ← var wad
  when (n ≠. 0) do
    again (do
      when ((n : E) &&& 1 ≠. 0) do y.set (muldiv x y wad)
      n.set (n / 2)
      when (n ≠. 0) do
        x.set (muldiv x x wad)
        -- A power that is zero stays so, and one more factor is to come.
        when (x =. 0) do y.set 0; n.set 0) (n ≠. 0)
  return y

/-- The protocol's part of a fee rate. -/
def protocolRate (f : E) : Build E := do
  let r ← var 0
  -- Above ten million: 2500000 and a tenth of what is above.
  cond (f ≤. 10000000) (r.set (min (f / 2) 2500000)) (r.set (f / 10 + 1500000))
  return r

/-- A deposit of two tokens into a pool of `c` and `d` with `e` shares. As the calculation is stated. -/
def deposit (put : Nat → E → Build Unit) (a b c d e f : E) : Build Unit := do
  require (e >. 0)
  let minted ← var 0
  cond (c =. 0) (do require (d >. 0); minted.set (muldiv b e d)) do
    minted.set (muldiv a e c)
    when (d >. 0) do (minted.set (min minted (muldiv b e d)))
  require (minted >. 0); require (minted ≥. f)
  let ca ← val (muldivUp minted c e)
  let cb ← val (muldivUp minted d e)
  require (ca ≤. a); require (cb ≤. b)
  put 1 minted; put 2 ca; put 3 cb

/-- The same with less work: the shares that a side pays for cost no more than the side (`Quotient.back_le`), and the side
that limits them costs all of it where there are at least as many shares as tokens (`Quotient.back`). -/
def depositShort (put : Nat → E → Build Unit) (a b c d e f : E) : Build Unit := do
  require (e >. 0)
  let out (minted ca cb : E) : Build Unit := do
    require (minted >. 0); require (minted ≥. f)
    put 1 minted; put 2 ca; put 3 cb
  let whole (m x r : E) (k : E → Build Unit) : Build Unit :=
    cond (r ≤. e) (k x) (do k (← val (muldivUp m r e)))
  cond (c =. 0) (do
      require (d >. 0)
      let q ← val (muldiv b e d)
      whole q b d fun cb => out q 0 cb) do
    let p ← val (muldiv a e c)
    cond (d =. 0) (whole p a c fun ca => out p ca 0) do
      let q ← val (muldiv b e d)
      cond (p ≤. q) (do let cb ← val (muldivUp p d e); whole p a c fun ca => out p ca cb)
        (do let ca ← val (muldivUp q c e); whole q b d fun cb => out q ca cb)

/-- What the fees on a purchase of `n` come to. -/
def fees (n : E) : E := (n * 195 + 9999) / bps + (n * 30 + 9999) / bps

/-- A purchase on a bonding curve, with its fees. As the calculation is stated. -/
def curve (put : Nat → E → Build Unit) (a b : E) : Build Unit := do
  require (a ≥. 10000000); require (b ≥. 10000000); require (b ≤. 91492610144)
  let budget ← val (min a b)
  let cash ← val (budget - budget / 20)
  let base ← var (cash * bps / 10225)
  for _ in [0, 1] do
    when (base + fees base >. cash) (base.set (base - 1))
  let bought ← val (min (muldivStrict base 1073000000000000 (30000000000 + base)) 793100000000000)
  let actual ← val (muldiv 30000000000 bought (1073000000000000 - bought) + 1)
  let spent ← val (actual + fees actual)
  require (spent ≤. cash); require (cash - spent ≤. 2)
  let used ← val (min (spent + spent / 19) budget)
  require (used - used / 20 =. spent)
  put 1 bought; put 2 used; put 3 (used / 20); put 4 spent; put 5 (a - used)

/-- The same with less work: what is bought costs what was paid for it (`Quotient.curve`), one step of the correction is
enough, and the last checks hold (`Quotient.budget`). -/
def curveShort (put : Nat → E → Build Unit) (a b : E) : Build Unit := do
  require (a ≥. 10000000); require (b ≥. 10000000); require (b ≤. 91492610144)
  let budget ← val (min a b)
  let cash ← val (budget - budget / 20)
  let base ← var (cash * bps / 10225)
  let spent ← var (base + fees base)
  when (spent >. cash) do base.set (base - 1); spent.set (base + fees base)
  let bought ← val (min (muldivStrict base 1073000000000000 (30000000000 + base)) 793100000000000)
  let used ← val (min (spent + spent / 19) budget)
  put 1 bought; put 2 used; put 3 (used / 20); put 4 spent; put 5 (a - used)

/-- `short` takes the two calculations that have a shorter form in that form. -/
def suite (short : Bool) : Program := program do
  let c ← accounts [{ size := some 48, writable := true, owned := true }] (some 80)
  let some acc := c.accounts[0]? | reject
  let put (i : Nat) (e : E) := acc.data.put (8 * i) e
  let arg (i : Nat) : E := c.data.u64 (8 * i)
  let a := arg 1; let b := arg 2; let c := arg 3; let d := arg 4; let e := arg 5
  let f := arg 6; let g := arg 7; let h := arg 8; let i := arg 9
  put 0 1; put 1 0; put 2 0; put 3 0; put 4 0; put 5 0
  let swap (exactIn : Bool) : Build Unit := do
    require (f ≥. 500000); require (f ≤. 890000000); require (g ≤. bps)
    let x ← val (a + c)
    let y ← val (b + d)
    require (x >. 0); require (y >. 0)
    let rate ← protocolRate f
    let amount ← var e
    unless exactIn do
      amount.set (muldiv y e (x + e))
      require (amount <. b)
    let fee ← val (muldivUp amount f nano)
    let share ← val (muldivUp amount rate nano)
    require (fee <. amount)
    let net ← val (amount - fee)
    let reinvest ← val (muldiv (fee - share) g bps)
    put 4 (fee - share - reinvest)
    put 5 share
    if exactIn then
      let gross ← val (muldiv y net (x + net))
      require (gross >. 0); require (gross <. b)
      put 1 gross; put 2 (a + net + reinvest); put 3 (b - gross)
    else
      put 1 net; put 2 (a + e); put 3 (b - amount + reinvest)
  choose (arg 0) [
    (1, do -- what a wallet may still buy
      require (a ≥. 10000000); require (c ≥. 1); require (c ≤. bps)
      let limit ← val (muldiv (max a b) c bps)
      put 1 limit
      let left ← var 0
      when (d <. limit) (left.set (limit - d))
      put 2 left
      when (e ≤. left) (put 3 1)),
    (2, do -- a claim, and its refund
      require (b >. 0); require (a ≤. b); require (c ≤. b)
      put 1 (muldiv a d b)
      put 2 (muldiv a (b - c) b)),
    (3, swap true),
    (4, swap false),
    (5, (if short then depositShort else deposit) put a b c d e f),
    (6, do -- a withdrawal
      require (a >. 0); require (a ≤. d)
      let p ← val (muldiv a b d)
      let q ← val (muldiv a c d)
      require (p ≥. e); require (q ≥. f)
      put 1 p; put 2 q),
    (7, (if short then curveShort else curve) put a b),
    (8, do -- a fee that falls with time and rises with volatility
      require (a ≤. 2); require (b ≥. 500000); require (b ≤. 890000000); require (c ≤. 65535)
      require (h ≤. 16777215); require (i ≤. 16777215)
      let price ← var b
      when (a =. 1) <| when (c >. 0) (require (e ≤. b / c))
      when (a =. 2) (require (e ≤. bps))
      when (a >. 0) <| when (d >. 0) do
        let k ← var c
        when (g ≥. f) (k.set (min ((g - f) / d) c))
        -- `k ≤ c`, and `c * e ≤ b` was checked.
        cond (a =. 1) (price.set (b -% k *% e)) do
          let factor ← powWad ((bps - e) * 100000000000000) k
          price.set (muldiv b factor wad)
      let extra ← val (muldivUp (h * h) i 100000000000)
      let total ← val (min (price + extra) 890000000)
      put 1 price; put 2 extra; put 3 total; put 4 (← protocolRate total)),
    (9, do -- what has vested
      when (f ≥. a) do
        let periods ← var e
        when (b >. 0) (periods.set (min ((f - a) / b) e))
        put 1 (c + periods * d)),
    (10, do
      put 1 (a - b - c - d); put 2 (e - f - g - h)),
    (11, do -- rent
      require (b ≤. 10485760); require (d ≤. 10485760); require (e ≤. 4294967295); require (f ≥. 1); require (f ≤. 2)
      let old ← val ((128 + b) * e * f)
      let new ← val ((128 + d) * e * f)
      put 1 old; put 2 new
      cond (c =. 0) (put 3 1) <| cond (c ≥. new) (put 3 1) <|
        when (b =. d) <| when (c ≤. a) <| when (a <. old) (put 3 1)),
    (12, do -- the price of a transaction
      require (a ≤. 1); require (b ≤. 4294967295); require (c ≤. 4294967295)
      require (d ≥. 32768); require (d ≤. 262144); require (d % 1024 =. 0); require (f ≥. 1); require (f ≤. 65535)
      let units ← val (min b 1400000)
      put 1 units; put 2 (min c 67108864)
      let tip ← var e
      when (a =. 0) do
        require (c >. 0)
        cond (e >. 13176245766935) (tip.set 18446744073709551615) do
          let p ← val (e * units)
          cond (p >. 18446744073708551616) (tip.set 0) (tip.set ((p + 999999) / 1000000))
      put 3 tip
      let fees ← val (5000 * f)
      cond (tip >. 18446744073709551615 - fees) (put 4 18446744073709551615) (put 4 (tip + fees))),
    (13, do -- the cost and the reward of a transaction
      require (a ≥. 1); require (a ≤. 12); require (b ≤. 16320); require (c ≤. 16320); require (d ≤. 16320)
      require (e ≤. 64); require (g ≤. 1400000); require (h ≤. 67108864)
      let data ← val (min f 65535)
      let pages ← var 1
      when (h >. 0) (pages.set ((h + 32767) / 32768))
      let bonus ← val (2500 * (a + b + c + d))
      let cost ← val (a * 720 + b * 2400 + c * 6690 + d * 4800 + e * 300 + data / 4 + g + pages * 8)
      -- The runtime's counter wraps.
      let reward ← val (min (i +% bonus) 1099511627775)
      put 1 cost
      put 2 (reward * 1000000 / (cost + 1))),
    (14, do -- the limits of a block
      require (a ≤. 50000000); require (b ≤. 50000000); require (c ≤. 20000000)
      require (d ≤. 4294967295); require (e ≤. 4294967295)
      let block ← val (a + d)
      let alloc ← val (b + e)
      let hot ← val (c + d)
      when (block ≤. 50000000) <| when (alloc ≤. 50000000) <| when (hot ≤. 20000000) (put 1 1)
      put 2 block; put 3 alloc; put 4 hot)]
  accept

def finance14 : Program := suite false
def finance14Short : Program := suite true

end SolanaLift.Surface.Finance14
