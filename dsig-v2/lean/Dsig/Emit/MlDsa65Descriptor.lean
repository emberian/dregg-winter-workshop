import Dsig.Emit.MlDsa.Machine

/-! # `mldsa65_verify`: knowledge of an ML-DSA-65 signature

Public: `A_hat` and `t1` (column `m.pub`) and the bits of `mu` (column `kin.mub`). The prover
knows `(c_tilde, z, h)` accepted by Algorithm 8. `A_hat = ExpandA(rho)` and `mu` are computed by
the verifier outside the circuit.

## Tables

* `m` (`2^16` rows): the mod-`q` row machine of `Dsig.Emit.MlDsa.Machine` running `mlProg`.
  - rows `0..3`: the constants `0`, `1`, `8192`, `3144`;
  - `zsAddr s j`: `z_s[j] + (gamma1 - beta - 1)`, free; `zxAddr s j`: the exact row
    `3144 + 8 zs`, a 23-bit number exactly when `zs ≤ 2 (gamma1 - beta) - 2`;
  - `cplAddr x`, `cmiAddr x`: the indicator bits of `c[x] = 1` and `c[x] = -1`;
  - `nttAddr p l j`: coefficient `j` after `l` layers of Algorithm 41 of polynomial `p`:
    `p < 5` is `z_p`, `p = 5` is `c`, `p = 6 + r` is `t1_r · 2^d`, `p = 12 + r` is `w'_approx,r`.
    Layer `0` of `w'_approx` is free: the prover supplies `w'_approx` and the circuit checks
    `NTT(w'_approx) = A_hat ∘ NTT(z) - NTT(c) ∘ NTT(t1 · 2^d)`;
  - `pwAddr r j i`: `i < 5` accumulates `Σ_s A_hat[r][s][j] · NTT(z_s)[j]`, `i = 5` is
    `NTT(w_r)[j] + NTT(c)[j] · NTT(t1_r 2^d)[j]`, `i = 6` asserts their difference is `0 mod q`.
* `h` (`2^11` rows, row `256 r + j`): `w = w'_approx,r[j]` in canonical form, its `Decompose`,
  the hint bit, `UseHint`, and the running hint weight, at most `omega` on the last row.
* `kin`, `kout` (`2^15` rows, row `2048 p + i` is bit `i` of the state before / after Keccak
  permutation `p`): permutations `0..6` absorb `mu || w1Encode(w1)`, permutation `7` is
  `SampleInBall`'s `H(c_tilde)` block 0 (whose input is the first 384 output bits of permutation `6`
  plus padding), and permutation `8` is `SampleInBall`'s squeeze block 1 (`kin[8] = kout[7]`).
* `st` (`2^9` rows): the 264 candidate bytes of `SampleInBall` across two SHAKE256 blocks (rows
  `0..263`), followed by done padding rows (`264..511`), with the rejection loop: `cur` is the
  index `i` being filled, a byte is accepted iff `byte ≤ cur ≤ 255`.
* `sp` (`2^6` rows): step `i` (filling index `207 + i`): the accepted byte `j`, the sign bit, and
  the value `c[j]` read before the step.
* `sb` (`2^14` rows, row `256 i + x`): `c[x]` before and after step `i`.

In this base descriptor the Keccak-f relation between `kin.bit` and `kout.bit` is the `keccak24`
call, which is not part of `Sat`. The pinned descriptor is `mlDsa65DescriptorK`
(`Dsig.Emit.MlDsa.KeccakF`), which adds the permutations as tables and drops the call.
-/
namespace Dsig.Emit.MlDsa

open Dsig.Ir

set_option autoImplicit false

/-! ## The program of `m` -/

def memLog : Nat := 16

def nttAddr (p l j : Nat) : Nat := 16384 + (p * 9 + l) * 256 + j
def zsAddr (s j : Nat) : Nat := 1024 + s * 256 + j
def zxAddr (s j : Nat) : Nat := 2304 + s * 256 + j
def cplAddr (x : Nat) : Nat := 3584 + x
def cmiAddr (x : Nat) : Nat := 3840 + x
def pwAddr (r j i : Nat) : Nat := 4096 + (r * 256 + j) * 7 + i

/-- `q - (gamma1 - beta - 1)`. -/
def zShift : Nat := 7856326

#guard zShift + (gamma1 - beta - 1) == q
-- `8 zs + 3144 < 2^23` iff `zs ≤ 2 (gamma1 - beta) - 2`.
#guard 8 * (2 * (gamma1 - beta) - 2) + 3144 < 2 ^ 23 && 8 * (2 * (gamma1 - beta) - 1) + 3144 == 2 ^ 23

def nttRow (p l j : Nat) : MemRow :=
  if l = 0 then
    if p < 5 then { op := 1, ax := zsAddr p j, ay := 1, zp := zShift }
    else if p = 5 then { op := 1, ax := cplAddr j, ay := cmiAddr j, zp := q - 1 }
    else if p < 12 then { op := 1, ax := 0, ay := 2, sa := 1 }
    else {}
  else
    let len := 128 >>> (l - 1)
    let z := zeta (2 ^ (l - 1) + j / (2 * len))
    if j % (2 * len) < len then
      { op := 1, ax := nttAddr p (l - 1) j, ay := nttAddr p (l - 1) (j + len), zp := z }
    else { op := 1, ax := nttAddr p (l - 1) (j - len), ay := nttAddr p (l - 1) j, zp := q - z }

def pwRow (r j i : Nat) : MemRow :=
  if i < 5 then
    { op := 1, sa := 1, ax := if i = 0 then 0 else pwAddr r j (i - 1), ay := nttAddr i 8 j }
  else if i = 5 then
    { op := 1, sc := 1, ax := nttAddr (12 + r) 8 j, au := nttAddr 5 8 j, ay := nttAddr (6 + r) 8 j }
  else { op := 1, zr := 1, ax := pwAddr r j 4, ay := pwAddr r j 5, zp := q - 1 }

def mlProg (a : Nat) : MemRow :=
  if a = 0 then { fx := 1, kc := 0 }
  else if a = 1 then { fx := 1, kc := 1 }
  else if a = 2 then { fx := 1, kc := 8192 }
  else if a = 3 then { fx := 1, kc := 3144 }
  else if 2304 ≤ a ∧ a < 3584 then { op := 1, ex := 1, ax := 3, ay := a - 1280, zp := 8 }
  else if 4096 ≤ a ∧ a < 14848 then
    pwRow ((a - 4096) / 7 / 256) ((a - 4096) / 7 % 256) ((a - 4096) % 7)
  else if 16384 ≤ a ∧ a < 57856 then
    nttRow ((a - 16384) / 256 / 9) ((a - 16384) / 256 % 9) ((a - 16384) % 256)
  else {}

/-! ## Helpers -/

def pre (T : Nat) (name : String) (f : Nat → Nat) : EmitColumn :=
  .preprocessedValues name ((List.range T).map f)

def b2n (b : Bool) : Nat := if b then 1 else 0

def names (w : String) (n : Nat) : List String := (List.range n).map fun j => s!"{w}{j}"

def boolGatesOf (tbl : String) (cs : List String) : List EmitPolyGate :=
  cs.map fun c => mkBoolGate s!"{tbl}b_{c}" tbl c

def gate (name tbl : String) (e : EmitExpr) : EmitPolyGate := { name := name, table := tbl, expr := e }

def c (n : String) : EmitExpr := .col n
def k (v : Nat) : EmitExpr := .const v
def one_minus (e : EmitExpr) : EmitExpr := .sub (.const 1) e

/-- Rows of `src` selected by `sel` read `tup` from the rows of `tgt`, addressed by index. -/
def pullIdx (name src tgt sel mult : String) (addr : EmitExpr) (vals tvals : List EmitExpr) :
    EmitLogUpPull :=
  { name := name, source := src, target := tgt, selector := .col sel, multiplicity := mult,
    sourceTuple := addr :: vals, targetTuple := .col "i" :: tvals }

/-! ## `h`: Decompose, UseHint, hint weight -/

def hLog : Nat := 11
def hLive : Nat := 1536

def wbBits := names "wb" 23
def wcBits := names "wc" 23
def hpBits := names "hp" 5
def sBits := names "s" 19
def sdBits := names "sd" 19
def dBitsH := names "d" 18
def oBits := names "o" 4
def eBits := names "e" 6

def hBitCols : List String :=
  wbBits ++ wcBits ++ hpBits ++ sBits ++ sdBits ++ dBitsH ++ oBits ++ eBits ++ ["pos", "hb", "c1", "c2"]

/-- Row of `kin` holding bit `n` of the message `mu || w1Encode(w1)`. -/
def kinRowOfMsgBit (n : Nat) : Nat := 2048 * (n / 1088) + n % 1088

def hTable : EmitTable :=
  { name := "h", logRows := hLog
    columns := (hBitCols ++ ["acc", "accin", "macc"]).map .committed ++
      [.preprocessedIndex "i",
       pre 2048 "live" fun t => b2n (t < hLive),
       pre 2048 "first" fun t => b2n (t == 0),
       pre 2048 "nf" fun t => b2n (1 ≤ t && t < hLive),
       pre 2048 "last" fun t => b2n (t == hLive - 1),
       pre 2048 "wa" fun t => if t < hLive then nttAddr (12 + t / 256) 0 (t % 256) else 0] ++
      (List.range 4).map fun b =>
        pre 2048 s!"ka{b}" fun t => if t < hLive then kinRowOfMsgBit (512 + 4 * t + b) else 0 }

def live (e : EmitExpr) : EmitExpr := .mul [c "live", e]

def g_h_canon : EmitPolyGate :=
  gate "h_canon" "h" (live (.sub (.add [packL wbBits, k 8191]) (packL wcBits)))

def g_h_dec : EmitPolyGate :=
  gate "h_dec" "h" (live (.sub (.add [packL wbBits, k (gamma2 - 1)])
    (.add [.mul [k (2 * gamma2), packL hpBits], packL sBits])))

def g_h_srange : EmitPolyGate :=
  gate "h_srange" "h" (live (.sub (.add [packL sBits, k 512]) (packL sdBits)))

def g_h_hp16 : EmitPolyGate :=
  gate "h_hp16" "h" (live (.mul [c "hp4", .add [c "hp0", c "hp1", c "hp2", c "hp3"]]))

def g_h_pos : EmitPolyGate :=
  gate "h_pos" "h" (live (.sub (packL dBitsH)
    (.add [.mul [c "pos", .sub (packL sBits) (k gamma2)],
    .mul [one_minus (c "pos"), .sub (k (gamma2 - 1)) (packL sBits)]])))

def g_h_use : EmitPolyGate :=
  gate "h_use" "h" (live (.sub (.add [packL oBits, .mul [k 16, c "c1"]])
    (.add [packL hpBits, .mul [c "hb", .sub (.mul [k 2, c "pos"]) (k 1)], .mul [k 16, c "c2"]])))

def g_h_acc : EmitPolyGate :=
  gate "h_acc" "h" (live (.sub (c "acc") (.add [c "accin", c "hb"])))

def g_h_acc0 : EmitPolyGate :=
  gate "h_acc0" "h" (.mul [c "first", c "accin"])

def g_h_weight : EmitPolyGate :=
  gate "h_weight" "h" (.mul [c "last", .sub (.add [c "acc", packL eBits]) (k omega)])

def hGates : List EmitPolyGate :=
  boolGatesOf "h" hBitCols ++ [
    -- `w ≤ q - 1`: `w + 8191` is a 23-bit number
    g_h_canon,
    -- `w + gamma2 - 1 = hp · 2 gamma2 + s`
    g_h_dec,
    -- `s ≤ 2 gamma2 - 1`: `s + 512` is a 19-bit number
    g_h_srange,
    -- `hp ≤ 16`
    g_h_hp16,
    -- `pos = [s ≥ gamma2]`, that is `[r0 > 0]`
    g_h_pos,
    -- `w1 ≡ hp + hb (2 pos - 1) (mod 16)`
    g_h_use,
    g_h_acc,
    g_h_acc0,
    g_h_weight]

def p_h_w : EmitLogUpPull :=
  pullIdx "h_w" "h" "m" "live" "m1" (c "wa") [packL wbBits] [valE]

def p_h_chain : EmitLogUpPull :=
  pullIdx "h_chain" "h" "h" "nf" "macc" (.sub (c "i") (k 1)) [c "accin"] [c "acc"]

def hPulls : List EmitLogUpPull :=
  [p_h_w,
   p_h_chain] ++
  (List.range 4).map fun b =>
    pullIdx s!"h_k{b}" "h" "kin" "live" s!"mw{b}" (c s!"ka{b}") [c s!"o{b}"] [c "blk"]

/-! ## `kin`, `kout`: the sponge wiring -/

def kLog : Nat := 15
def kRowsN : Nat := 32768
def msgBits : Nat := 512 + 4 * hLive

#guard msgBits == 6656 && msgBits == 6 * 1088 + 128

/-- The fixed block bit of row `2048 p + i` of `kin`, when it has one. -/
def kinConst (p i : Nat) : Option Nat :=
  if i ≥ 1088 then some 0
  else if p < 7 then
    let n := 1088 * p + i
    if n < msgBits then none
    else some (b2n (n < msgBits + 5 || i == 1087))
  else if p == 7 then
    if i < 384 then some 0
    else some (b2n (i < 389 || i == 1087))
  else some 0

/-- Rows whose state bit is `prev XOR blk`, `prev` being a bit of an earlier output. -/
def kinXor (p i : Nat) : Bool :=
  i < 1600 && ((1 ≤ p && p < 7) || (p == 7 && i < 384) || p == 8)

def kinTable : EmitTable :=
  { name := "kin", logRows := kLog
    columns := (["bit", "blk", "prev"] ++ names "mw" 4).map .committed ++
      [.pubCol "mub", .preprocessedIndex "i",
       pre kRowsN "sx" fun r => b2n (kinXor (r / 2048) (r % 2048)),
       pre kRowsN "pa" fun r =>
         if kinXor (r / 2048) (r % 2048) then
           2048 * (r / 2048 - 1) + r % 2048
         else 0,
       pre kRowsN "isc" fun r => b2n (kinConst (r / 2048) (r % 2048)).isSome,
       pre kRowsN "cv" fun r => (kinConst (r / 2048) (r % 2048)).getD 0,
       pre kRowsN "ismu" fun r => b2n (r < 512)] }

def koutTable : EmitTable :=
  { name := "kout", logRows := kLog
    columns := (["bit", "mp", "ms"] ++ names "mb" 8).map .committed ++ [.preprocessedIndex "i"] }

def g_k_xor : EmitPolyGate :=
  gate "k_xor" "kin" (.mul [c "sx", .sub (.add [c "bit", .mul [k 2, c "prev", c "blk"]])
    (.add [c "prev", c "blk"])])

def g_k_plain : EmitPolyGate :=
  gate "k_plain" "kin" (.mul [one_minus (c "sx"), .sub (c "bit") (c "blk")])

def g_k_const : EmitPolyGate :=
  gate "k_const" "kin" (.mul [c "isc", .sub (c "blk") (c "cv")])

def g_k_mu : EmitPolyGate :=
  gate "k_mu" "kin" (.mul [c "ismu", .sub (c "blk") (c "mub")])

def kGates : List EmitPolyGate :=
  boolGatesOf "kin" ["bit", "blk", "prev"] ++ [
    g_k_xor,
    g_k_plain,
    g_k_const,
    g_k_mu]

def p_k_prev : EmitLogUpPull :=
  pullIdx "k_prev" "kin" "kout" "sx" "mp" (c "pa") [c "prev"] [c "bit"]

def kPulls : List EmitLogUpPull :=
  [p_k_prev]

def keccakCall : EmitKeccakCall :=
  { name := "mldsa_perm", variant := "keccak24", input := ("kin", "bit"), midpoint := none,
    output := ("kout", "bit") }

/-! ## `st`, `sp`, `sb`: SampleInBall -/

def stBytes := names "b" 8
def stDl := names "dl" 9
def stDd := names "dd" 6

def stLog : Nat := 9
def stRowsN : Nat := 512
def stLive : Nat := 264

/-- Row of `kout` holding bit `n` of `H(c_tilde)` (first two SHAKE256 rate blocks, `n < 2176`). -/
def sibOutRow (n : Nat) : Nat :=
  if n < 1088 then 7 * 2048 + n else 8 * 2048 + (n - 1088)

def stTable : EmitTable :=
  { name := "st", logRows := stLog
    columns := (stBytes ++ stDl ++ stDd ++ ["le", "dn", "acc", "cur", "nxt", "itag", "mst", "mch"]).map
        .committed ++
      [.preprocessedIndex "i",
       pre stRowsN "first" fun t => b2n (t == 0),
       pre stRowsN "nf" fun t => b2n (1 ≤ t),
       pre stRowsN "last" fun t => b2n (t == stLive - 1)] ++
      (List.range 8).map fun b =>
        pre stRowsN s!"ba{b}" fun t => if t < stLive then sibOutRow (64 + 8 * t + b) else 0 }

def g_st_first : EmitPolyGate :=
  gate "st_first" "st" (.mul [c "first", .sub (c "cur") (k (256 - tau))])

def g_st_le : EmitPolyGate :=
  gate "st_le" "st" (.sub (packL stDl)
    (.add [.mul [c "le", .sub (c "cur") (packL stBytes)],
    .mul [one_minus (c "le"), .sub (packL stBytes) (.add [c "cur", k 1])]]))

def g_st_dn : EmitPolyGate :=
  gate "st_dn" "st" (.mul [c "dn", .sub (c "cur") (k 256)])

def g_st_live : EmitPolyGate :=
  gate "st_live" "st" (.mul [one_minus (c "dn"), .sub (k 255) (.add [c "cur", packL stDd])])

def g_st_acc : EmitPolyGate :=
  gate "st_acc" "st" (.sub (c "acc") (.mul [c "le", one_minus (c "dn")]))

def g_st_nxt : EmitPolyGate :=
  gate "st_nxt" "st" (.sub (c "nxt") (.add [c "cur", c "acc"]))

def g_st_tag : EmitPolyGate :=
  gate "st_tag" "st" (.sub (c "itag") (.mul [c "acc", c "cur"]))

def g_st_done : EmitPolyGate :=
  gate "st_done" "st" (.mul [c "last", .sub (c "nxt") (k 256)])

def stGates : List EmitPolyGate :=
  boolGatesOf "st" (stBytes ++ stDl ++ stDd ++ ["le", "dn", "acc"]) ++ [
    g_st_first,
    -- `le = [byte ≤ cur]`
    g_st_le,
    -- `dn = [cur = 256]`, otherwise `cur ≤ 255`
    g_st_dn,
    g_st_live,
    g_st_acc,
    g_st_nxt,
    g_st_tag,
    g_st_done]

def p_st_chain : EmitLogUpPull :=
  pullIdx "st_chain" "st" "st" "nf" "mch" (.sub (c "i") (k 1)) [c "cur"] [c "nxt"]

def stPulls : List EmitLogUpPull :=
  [p_st_chain] ++
  (List.range 8).map fun b =>
    { name := s!"st_b{b}", source := "st", target := "kout", selector := .const 1,
      multiplicity := s!"mb{b}", sourceTuple := [c s!"ba{b}", c s!"b{b}"],
      targetTuple := [c "i", c "bit"] }

def spTable : EmitTable :=
  { name := "sp", logRows := 6
    columns := ["j", "s", "rvp", "rvm", "msp"].map .committed ++
      [.preprocessedIndex "i",
       pre 64 "live" fun i => b2n (i < tau),
       pre 64 "tag" fun i => if i < tau then 256 - tau + i else 0,
       pre 64 "sa" fun i => if i < tau then sibOutRow i else 0,
       pre 64 "base" fun i => if i < tau then 256 * i else 0] }

def spGates : List EmitPolyGate := boolGatesOf "sp" ["s"]

def p_sp_sign : EmitLogUpPull :=
  pullIdx "sp_sign" "sp" "kout" "live" "ms" (c "sa") [c "s"] [c "bit"]

def p_sp_read : EmitLogUpPull :=
  pullIdx "sp_read" "sp" "sb" "live" "mrv" (.add [c "base", c "j"]) [c "rvp", c "rvm"]
    [c "plp", c "mip"]

def spPulls : List EmitLogUpPull :=
  [{ name := "sp_byte", source := "sp", target := "st", selector := c "live", multiplicity := "mst",
     sourceTuple := [c "tag", c "j"], targetTuple := [c "itag", packL stBytes] },
   p_sp_sign,
   p_sp_read]

def sbRowsN : Nat := 16384
def sbLive : Nat := 256 * tau

def sbTable : EmitTable :=
  { name := "sb", logRows := 14
    columns := ["pl", "mi", "plp", "mip", "e", "inv", "j", "s", "rvp", "rvm", "mrv", "mnx"].map
        .committed ++
      [.preprocessedIndex "i",
       pre sbRowsN "live" fun r => b2n (r < sbLive),
       pre sbRowsN "dsel" fun r => b2n (r < sbLive && r % 256 == 256 - tau + r / 256),
       pre sbRowsN "xc" fun r => r % 256,
       pre sbRowsN "blk" fun r => if r < sbLive then r / 256 else 0,
       pre sbRowsN "nfb" fun r => b2n (256 ≤ r && r < sbLive),
       pre sbRowsN "fb" fun r => b2n (r < 256),
       pre sbRowsN "lastb" fun r => b2n (sbLive - 256 ≤ r && r < sbLive),
       pre sbRowsN "pa" fun r => if 256 ≤ r && r < sbLive then r - 256 else 0,
       pre sbRowsN "mpa" fun r => cplAddr (r % 256),
       pre sbRowsN "mma" fun r => cmiAddr (r % 256)] }

/-- `e · new + (1 - e) · (dsel · rv + (1 - dsel) · old)`: Algorithm 29 steps 10 and 11 at position
    `x`, with `e = [x = j]` and `dsel = [x = i]`. -/
def sbNext (new rv old : EmitExpr) : EmitExpr :=
  .add [.mul [c "e", new],
    .mul [one_minus (c "e"), .add [.mul [c "dsel", rv], .mul [one_minus (c "dsel"), old]]]]

def g_sb_eq : EmitPolyGate :=
  gate "sb_eq" "sb" (live (.mul [c "e", .sub (c "xc") (c "j")]))

def g_sb_ne : EmitPolyGate :=
  gate "sb_ne" "sb" (live (.mul [one_minus (c "e"),
    .sub (.mul [.sub (c "xc") (c "j"), c "inv"]) (k 1)]))

def g_sb_pl : EmitPolyGate :=
  gate "sb_pl" "sb" (live (.sub (c "pl") (sbNext (one_minus (c "s")) (c "rvp") (c "plp"))))

def g_sb_mi : EmitPolyGate :=
  gate "sb_mi" "sb" (live (.sub (c "mi") (sbNext (c "s") (c "rvm") (c "mip"))))

def g_sb_init_pl : EmitPolyGate :=
  gate "sb_init_pl" "sb" (.mul [c "fb", c "plp"])

def g_sb_init_mi : EmitPolyGate :=
  gate "sb_init_mi" "sb" (.mul [c "fb", c "mip"])

def sbGates : List EmitPolyGate :=
  boolGatesOf "sb" ["pl", "mi", "plp", "mip", "e", "s"] ++ [
    g_sb_eq,
    g_sb_ne,
    g_sb_pl,
    g_sb_mi,
    g_sb_init_pl,
    g_sb_init_mi]

def p_sb_step : EmitLogUpPull :=
  pullIdx "sb_step" "sb" "sp" "live" "msp" (c "blk") [c "j", c "s", c "rvp", c "rvm"]
    [c "j", c "s", c "rvp", c "rvm"]

def p_sb_prev : EmitLogUpPull :=
  pullIdx "sb_prev" "sb" "sb" "nfb" "mnx" (c "pa") [c "plp", c "mip"] [c "pl", c "mi"]

def p_sb_out_pl : EmitLogUpPull :=
  pullIdx "sb_out_pl" "sb" "m" "lastb" "m2" (c "mpa") [c "pl"] [valE]

def p_sb_out_mi : EmitLogUpPull :=
  pullIdx "sb_out_mi" "sb" "m" "lastb" "m3" (c "mma") [c "mi"] [valE]

def sbPulls : List EmitLogUpPull :=
  [p_sb_step,
   p_sb_prev,
   p_sb_out_pl,
   p_sb_out_mi]

/-! ## The descriptor -/

def mlDsa65Descriptor : CanonicalDescriptor :=
  { tables := [memTable memLog mlProg, hTable, kinTable, koutTable, stTable, spTable, sbTable]
    polyGates := memGates ++ hGates ++ kGates ++ stGates ++ spGates ++ sbGates
    logupPulls := memPulls ++ hPulls ++ kPulls ++ stPulls ++ spPulls ++ sbPulls
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [keccakCall] }

#guard (validateDescriptor mlDsa65Descriptor).isOk

end Dsig.Emit.MlDsa
