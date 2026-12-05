import Dsig.Ir.UnifiedSatAndDcbor

/-! # Real-world primitive descriptors

Descriptor generators for the circuits of `crates/dsig-realcrypto`, emitted to
`crates/dsig-realcrypto/descriptors/`.

## `sha256_compress`: knowledge of a block `M` with `compress(H_in, M) = H_out`

`compileSha256CompressDescriptor logRows` (`logRows ≥ 7`) is one table `round` of `2^logRows`
rows. Row `t < 64` is round `t`, row `64` is the feed-forward, every later row is padding.
Which row is which is fixed by preprocessed 0/1 columns (`rnd`, `sched`, `fin`, `live`, and the
schedule push masks `pw2 pw7 pw15 pw16`), so no committed value can turn a padding row into a
round, and every gate is multiplied by its row-kind selector.

Committed per row (`x0 .. x31` are the bits of a word `x`, little-endian, each with a
booleanity gate on every row; `[x] = Σ 2^j x_j`):
* `a b c e f g`: bits of the working variables `a, b, c, e, f, g` entering the round;
  `d`, `h`: the remaining two as field values;
* `w`: bits of the schedule word `W_t`; for `t < 16` these are the message words, unconstrained;
* `wm2`, `wm15`: bits of `W_{t-2}`, `W_{t-15}`; `wm7`, `wm16`: values of `W_{t-7}`, `W_{t-16}`;
* `anew`, `enew`: the values of `a`, `e` after the round;
* `ca0..2`, `ce0..2`, `cw0..1`, `cf0..7`: carry bits.

Gates (`Σ0 Σ1 σ0 σ1 Ch Maj` are written bitwise, XOR of three bits as
`x + y + z - 2(xy + yz + zx) + 4xyz`, rotations and shifts as bit re-indexing):
* `round_e`: `rnd · (d + h + Σ1[e] + Ch[e,f,g] + K_t + [w] - enew - 2^32 [ce]) = 0`;
* `round_a`: `rnd · (enew + 2^32 [ce] + Σ0[a] + Maj[a,b,c] - anew - 2^32 [ca] - d) = 0`
  (`enew + 2^32 [ce] - d` is the unreduced `T1`);
* `sched`:   `sched · (σ1[wm2] + wm7 + σ0[wm15] + wm16 - [w] - 2^32 [cw]) = 0` for `16 ≤ t < 64`;
* `fin_i`:   `fin · (hin_i + V_i - hout_i - 2^32 cf_i) = 0`, `V = ([a],[b],[c],d,[e],[f],[g],h)`.

Buses:
* `sha_state` chains the eight working variables: row `t ≤ 64` pops `(t, V)`, round `t` pushes
  `(t + 1, anew, [a], [b], [c], enew, [e], [f], [g])`, and the feed-forward row pushes
  `(0, hin_0 .. hin_7)`, closing the cycle on the public `H_in`. Every pushed word is popped as the
  bits of a later row (or as `d`/`h`, which are the bits of the row before), so `anew`, `enew`, `d`,
  `h` are range-checked to `[0, 2^32)` by the bus, and with them every carry is exact.
* `sha_sched` delivers `W_s` from row `s` to its four consumers `s + 2, s + 7, s + 15, s + 16`:
  row `s` pushes `(s, [w])` once per consumer in range (masks `pw_k`), row `t` pops
  `(t - 2, [wm2])`, `(t - 7, wm7)`, `(t - 15, [wm15])`, `(t - 16, wm16)` when `sched`.

Once the booleanity gates make the bit columns bits and the buses bound the field-valued columns
below `2^32`, every round, schedule and feed-forward gate expression is below `2^36 < p61` in
absolute value, so its equation over `Fp61` is an equation over `ℤ`. (A booleanity gate on an
arbitrary field element is not small; `Dsig.Ir.IntReflect.bit_of_bool` uses that `p61` is prime.)

Soundness is `Dsig.Emit.RealCrypto.Sound.sha256Compress_sound` (`Dsig.Emit.Sha256CompressSound`):
a satisfying assignment with `hin`, `hout` on row `64` yields a block `m` with
`sha256Compress hin m = hout`. This is about `Sat`, the exact relation; the Rust verifier checks it
through a PIOP with its own soundness error. `Dsig.Emit.Sha256CompressFalsifiers` has the witness generator and the
falsifiers. Completeness (the honest witness satisfies the descriptor for every block) is checked by
evaluation on one block there and is not proved.
-/
namespace Dsig.Emit.RealCrypto

open Dsig.Ir

set_option autoImplicit false

/-! ## FIPS 180-4 SHA-256 compression (specification) -/

/-- §4.2.2 round constants. -/
def shaK : List Nat := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- §5.3.3 initial hash value. -/
def shaH0 : Vector UInt32 8 :=
  #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def rotr (x : UInt32) (r : UInt32) : UInt32 := (x >>> r) ||| (x <<< (32 - r))

def bigSigma0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
def bigSigma1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
def smallSigma0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
def smallSigma1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
def chF (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)
def majF (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- §6.2.2 step 1: `W_0 .. W_(15 + n)`. -/
def schedPrefix (m : Vector UInt32 16) : Nat → List UInt32
  | 0 => m.toList
  | n + 1 =>
    let ws := schedPrefix m n
    ws ++ [smallSigma1 (ws.getD (n + 14) 0) + ws.getD (n + 9) 0 + smallSigma0 (ws.getD (n + 1) 0) +
      ws.getD n 0]

/-- `W_0 .. W_63`. -/
def scheduleList (m : Vector UInt32 16) : List UInt32 := schedPrefix m 48

/-- One round of §6.2.2 step 3 on `(a, b, c, d, e, f, g, h)`. -/
def roundStep (s : Vector UInt32 8) (k w : UInt32) : Vector UInt32 8 :=
  let t1 := s[7] + bigSigma1 s[4] + chF s[4] s[5] s[6] + k + w
  let t2 := bigSigma0 s[0] + majF s[0] s[1] s[2]
  #v[t1 + t2, s[0], s[1], s[2], s[3] + t1, s[4], s[5], s[6]]

/-- The working variables entering round `t` (`t = 64`: after the last round). -/
def roundState (hin : Vector UInt32 8) (ws : Nat → UInt32) : Nat → Vector UInt32 8
  | 0 => hin
  | t + 1 => roundStep (roundState hin ws t) (UInt32.ofNat (shaK.getD t 0)) (ws t)

/-- FIPS 180-4 §6.2.2: `H_out = H_in + (a..h after 64 rounds)`. -/
def sha256Compress (hin : Vector UInt32 8) (m : Vector UInt32 16) : Vector UInt32 8 :=
  let ws := scheduleList m
  let v := roundState hin (fun t => ws.getD t 0) 64
  Vector.ofFn fun i => hin[i] + v[i]

/-- The padded one-block message `"abc"`. -/
def abcBlock : Vector UInt32 16 :=
  #v[0x61626380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x18]

#guard sha256Compress shaH0 abcBlock ==
  #v[0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad]

/-! ## Expression helpers -/

/-- `Σ xs`, using the IR's arity rules (`add` needs two or more terms). -/
def sumE : List EmitExpr → EmitExpr
  | [] => .const 0
  | [x] => x
  | xs => .add xs

def bitCol (w : String) (j : Nat) : String := s!"{w}{j}"
def bitE (w : String) (j : Nat) : EmitExpr := .col (bitCol w j)

/-- `2^j · e`. -/
def scaled (j : Nat) (e : EmitExpr) : EmitExpr :=
  if j = 0 then e else .mul [.const (2 ^ j), e]

/-- `Σ_{j < 32} 2^j f(j)`. -/
def wordOf (f : Nat → EmitExpr) : EmitExpr :=
  sumE ((List.range 32).map fun j => scaled j (f j))

/-- `[w] = Σ 2^j w_j`. -/
def packE (w : String) : EmitExpr := wordOf (bitE w)

def xor2E (x y : EmitExpr) : EmitExpr :=
  .sub (.add [x, y]) (.mul [.const 2, x, y])

def xor3E (x y z : EmitExpr) : EmitExpr :=
  .add [x, y, z, .neg (.mul [.const 2, .add [.mul [x, y], .mul [y, z], .mul [x, z]]]),
    .mul [.const 4, x, y, z]]

/-- `rotr r1 ^ rotr r2 ^ rotr r3` on the bits of `w`. -/
def bigSigmaE (w : String) (r1 r2 r3 : Nat) : EmitExpr :=
  wordOf fun j => xor3E (bitE w ((j + r1) % 32)) (bitE w ((j + r2) % 32)) (bitE w ((j + r3) % 32))

/-- `rotr r1 ^ rotr r2 ^ (· >>> s)` on the bits of `w`. -/
def smallSigmaE (w : String) (r1 r2 s : Nat) : EmitExpr :=
  wordOf fun j =>
    let x := bitE w ((j + r1) % 32)
    let y := bitE w ((j + r2) % 32)
    if j + s < 32 then xor3E x y (bitE w (j + s)) else xor2E x y

def chE (e f g : String) : EmitExpr :=
  wordOf fun j => .add [.mul [bitE e j, bitE f j], .mul [.sub (.const 1) (bitE e j), bitE g j]]

def majE (a b c : String) : EmitExpr :=
  wordOf fun j =>
    let x := bitE a j
    let y := bitE b j
    let z := bitE c j
    .sub (.add [.mul [x, y], .mul [x, z], .mul [y, z]]) (.mul [.const 2, x, y, z])

/-- `Σ_{j < n} 2^j c_j` over carry bits `c0 .. c(n-1)`. -/
def carryE (c : String) (n : Nat) : EmitExpr :=
  sumE ((List.range n).map fun j => scaled j (bitE c j))

def two32 : Nat := 2 ^ 32

/-! ## The descriptor -/

def bitWords : List String := ["a", "b", "c", "e", "f", "g", "w", "wm2", "wm15"]
def valueCols : List String := ["d", "h", "wm7", "wm16", "anew", "enew"]
def carryCols : List (String × Nat) := [("ca", 3), ("ce", 3), ("cw", 2), ("cf", 8)]

/-- The `i`-th working variable of the row as an affine expression. -/
def stateWord : Nat → EmitExpr
  | 0 => packE "a"
  | 1 => packE "b"
  | 2 => packE "c"
  | 3 => .col "d"
  | 4 => packE "e"
  | 5 => packE "f"
  | 6 => packE "g"
  | _ => .col "h"

def mask (T : Nat) (p : Nat → Bool) : List Nat :=
  (List.range T).map fun r => if p r then 1 else 0

def tbl : String := "round"

def sel (s : String) (e : EmitExpr) : EmitExpr := .mul [.col s, e]

/-- Row `s` feeds the schedule pop at offset `k` of row `s + k`. -/
def consumer (k s : Nat) : Bool := 16 ≤ s + k && s + k < 64

def bitColumns : List String :=
  bitWords.flatMap (fun w => (List.range 32).map (bitCol w)) ++
  carryCols.flatMap (fun (c, n) => (List.range n).map (bitCol c))

def roundColumns (T : Nat) : List EmitColumn :=
  [.preprocessedIndex "i",
   .preprocessedValues "rnd" (mask T (· < 64)),
   .preprocessedValues "sched" (mask T fun r => 16 ≤ r && r < 64),
   .preprocessedValues "fin" (mask T (· == 64)),
   .preprocessedValues "live" (mask T (· ≤ 64)),
   .preprocessedValues "k" ((List.range T).map fun r => if r < 64 then shaK.getD r 0 else 0),
   .preprocessedValues "pw2" (mask T (consumer 2)),
   .preprocessedValues "pw7" (mask T (consumer 7)),
   .preprocessedValues "pw15" (mask T (consumer 15)),
   .preprocessedValues "pw16" (mask T (consumer 16))] ++
  (List.range 8).map (fun i => .pubCol s!"hin{i}") ++ (List.range 8).map (fun i => .pubCol s!"hout{i}") ++
  bitColumns.map .committed ++ valueCols.map .committed

def boolGates : List EmitPolyGate := bitColumns.map fun c => mkBoolGate s!"bool_{c}" tbl c

/-- `T1 = h + Σ1(e) + Ch(e, f, g) + K_t + W_t`, unreduced. -/
def t1Terms : List EmitExpr := [.col "h", bigSigmaE "e" 6 11 25, chE "e" "f" "g", .col "k", packE "w"]

def roundEGate : EmitPolyGate :=
  { name := "round_e", table := tbl,
    expr := sel "rnd" (.sub (.add (.col "d" :: t1Terms))
      (.add [.col "enew", .mul [.const two32, carryE "ce" 3]])) }

def roundAGate : EmitPolyGate :=
  { name := "round_a", table := tbl,
    expr := sel "rnd" (.sub
      (.add [.col "enew", .mul [.const two32, carryE "ce" 3], bigSigmaE "a" 2 13 22, majE "a" "b" "c"])
      (.add [.col "anew", .mul [.const two32, carryE "ca" 3], .col "d"])) }

def schedGate : EmitPolyGate :=
  { name := "sched", table := tbl,
    expr := sel "sched" (.sub
      (.add [smallSigmaE "wm2" 17 19 10, .col "wm7", smallSigmaE "wm15" 7 18 3, .col "wm16"])
      (.add [packE "w", .mul [.const two32, carryE "cw" 2]])) }

def finGate (i : Nat) : EmitPolyGate :=
  { name := s!"fin_{i}", table := tbl,
    expr := sel "fin" (.sub (.add [.col s!"hin{i}", stateWord i])
      (.add [.col s!"hout{i}", .mul [.const two32, bitE "cf" i]])) }

def finGates : List EmitPolyGate := (List.range 8).map finGate

def statePop : EmitLinMemTerm :=
  { op := "pop", table := tbl, multiplicity := .col "live",
    tuple := .col "i" :: (List.range 8).map stateWord }

def statePush : EmitLinMemTerm :=
  { op := "push", table := tbl, multiplicity := .col "rnd",
    tuple := [.add [.col "i", .const 1], .col "anew", packE "a", packE "b", packE "c",
      .col "enew", packE "e", packE "f", packE "g"] }

def stateSeed : EmitLinMemTerm :=
  { op := "push", table := tbl, multiplicity := .col "fin",
    tuple := .const 0 :: (List.range 8).map fun i => .col s!"hin{i}" }

def schedPop (k : Nat) (v : EmitExpr) : EmitLinMemTerm :=
  { op := "pop", table := tbl, multiplicity := .col "sched", tuple := [.sub (.col "i") (.const k), v] }

def schedPush (m : String) : EmitLinMemTerm :=
  { op := "push", table := tbl, multiplicity := .col m, tuple := [.col "i", packE "w"] }

def stateBus : EmitLinMemBus := { name := "sha_state", terms := [statePop, statePush, stateSeed] }

def schedBus : EmitLinMemBus :=
  { name := "sha_sched"
    terms := [schedPush "pw2", schedPush "pw7", schedPush "pw15", schedPush "pw16",
      schedPop 2 (packE "wm2"), schedPop 7 (.col "wm7"), schedPop 15 (packE "wm15"),
      schedPop 16 (.col "wm16")] }

def compileSha256CompressDescriptor (logRows : Nat) : CanonicalDescriptor :=
  { tables := [{ name := tbl, logRows := logRows, columns := roundColumns (1 <<< logRows) }]
    polyGates := boolGates ++ [roundEGate, roundAGate, schedGate] ++ finGates
    logupPulls := []
    linmemBuses := [stateBus, schedBus]
    beforeBounds := []
    keccakCalls := [] }

def sha256CompressDescriptor : CanonicalDescriptor := compileSha256CompressDescriptor 7

def realCryptoEmittedDescriptors : List (String × CanonicalDescriptor) := [
  ("sha256_compress", sha256CompressDescriptor)
]

#guard realCryptoEmittedDescriptors.all (fun (_, d) => (validateDescriptor d).isOk)

end Dsig.Emit.RealCrypto
