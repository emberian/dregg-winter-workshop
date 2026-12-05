import Dsig.Emit.MlDsa65Descriptor
import Dsig.Emit.MlDsa.KeccakBits

/-! # Keccak-f[1600] inside the `mldsa65_verify` descriptor

`mlDsa65DescriptorK` is `mlDsa65Descriptor` with three more tables and five LinMem buses that
constrain the nine Keccak-f[1600] permutations of the sponge, and with no `keccak24` call. Its
`Sat` implies the old descriptor's `Sat` and the relation the call stood for
(`Dsig.Emit.MlDsa.KeccakFSound`), so nothing is left for a coprocessor.

* `kf` (`2^8` rows): row `24 p + r` (`p < 9`, `r < 24`) is round `r` of permutation `p`. Columns:
  the state bits `a{n}` entering the round (`n = 64 l + z`, lane `l = x + 5 y`), the theta column
  parities `cx{x}z{z}` (XOR of the five bits of column `x` at `z`), the theta offsets
  `dx{x}z{z}` (`c[x-1][z] XOR c[x+1][z-1]`), and the round output `o{n}`, which is
  `iota ∘ chi ∘ pi ∘ rho` of `a XOR d`. Every one of them is a bit. The theta output itself is not
  committed: `chi` reads it as `a XOR d`, which keeps every gate at degree at most `8` and the
  table below the `4096`-column bound.
* `kpin`, `kpout` (`2^10` rows): row `64 p + w` holds the bits `b0 .. b31` of rows
  `32 (64 p + w) + j` of `kin` / `kout`, so bit `j` of row `64 p + w` is state bit `32 w + j` of
  permutation `p`.

Buses (all tuples start with a distinct row index, so a popped tuple names its pushing row):
* `kf_chain`: round `r < 23` pushes `(i + 1, o as 50 words)`, round `r ≥ 1` pops `(i, a as words)`.
* `kf_bin`, `kf_bout`: every row of `kin` / `kout` pushes `(i, bit)`; every row of `kpin` /
  `kpout` pops `(32 i + j, b{j})` for `j < 32`.
* `kf_win`: `kpin` rows with `p < 9` and `w < 50` push `(i, Σ 2^j b{j})`; round 0 pops `(64 p + w, word w of a)`.
* `kf_wout`: round 23 pushes `(64 p + w, word w of o)`; `kpout` rows with `p < 9` and `w < 50` pop
  `(i, Σ 2^j b{j})`.

Once its columns are bits every gate expression is a small integer (at most `2^10` in absolute
value), and every tuple entry is below `2^32`, so every equation over `Fp61` is one over `ℤ`.
-/
namespace Dsig.Emit.MlDsa

open Dsig.Ir

set_option autoImplicit false

/-! ## Indices -/

def kfLog : Nat := 8
def kfRowsN : Nat := 256
def kfLive : Nat := 216
def kpLog : Nat := 10
def kpRowsN : Nat := 1024
def kpLive : Nat := 576

def rcBit (r z : Nat) : Nat := b2n ((keccakRC.getD r 0).toNat.testBit z)

/-! ## Column names -/

def aCol (n : Nat) : String := s!"a{n}"
def oCol (n : Nat) : String := s!"o{n}"
def cCol (x z : Nat) : String := s!"cx{x}z{z}"
def dCol (x z : Nat) : String := s!"dx{x}z{z}"
def rcCol (z : Nat) : String := s!"rc{z}"
def pbCol (j : Nat) : String := s!"b{j}"

def stateCols (f : Nat → String) : List String := (List.range 1600).map f

def parCols : List String :=
  (List.range 5).flatMap fun x => (List.range 64).flatMap fun z => [cCol x z, dCol x z]

def kfBitCols : List String := stateCols aCol ++ parCols ++ stateCols oCol

/-! ## Expressions -/

def xor2K (x y : EmitExpr) : EmitExpr := .sub (.add [x, y]) (.mul [.const 2, x, y])

def xor3K (x y z : EmitExpr) : EmitExpr :=
  .add [x, y, z, .neg (.mul [.const 2, .add [.mul [x, y], .mul [y, z], .mul [x, z]]]),
    .mul [.const 4, x, y, z]]

/-- `e0 XOR ((NOT e1) AND e2)` on bits. -/
def chiK (e0 e1 e2 : EmitExpr) : EmitExpr :=
  let ne := EmitExpr.sub (.const 1) e1
  .sub (.add [e0, .mul [ne, e2]]) (.mul [.const 2, e0, ne, e2])

/-- `Σ_{j < 32} 2^j col (32 w + j)`. -/
def wordK (f : Nat → String) (w : Nat) : EmitExpr :=
  .add ((List.range 32).map fun j => .mul [.const (2 ^ j), .col (f (32 * w + j))])

/-- `Σ_{j < 32} 2^j b{j}`. -/
def packK : EmitExpr := .add ((List.range 32).map fun j => .mul [.const (2 ^ j), .col (pbCol j)])

/-- XOR of the five bits of column `x` at `z`. -/
def parK (x z : Nat) : EmitExpr :=
  let a := fun y => EmitExpr.col (aCol (kn (x + 5 * y) z))
  xor2K (xor2K (xor2K (xor2K (a 0) (a 1)) (a 2)) (a 3)) (a 4)

/-- The theta output of bit `z` of lane `l`: `a XOR d`. -/
def thetaK (l z : Nat) : EmitExpr := xor2K (.col (aCol (kn l z))) (.col (dCol (l % 5) z))

/-- Bit `z` of lane `i` after `pi ∘ rho ∘ theta`. -/
def eK (i z : Nat) : EmitExpr := thetaK (piSrc i) (rhoSrc (piSrc i) z)

/-- Bit `z` of lane `i` of the round output. -/
def outK (i z : Nat) : EmitExpr :=
  let y := 5 * (i / 5)
  let ch := chiK (eK i z) (eK ((i + 1) % 5 + y) z) (eK ((i + 2) % 5 + y) z)
  if i = 0 then xor2K ch (.col (rcCol z)) else ch

/-! ## Tables -/

/-- Preprocessed columns come first, so that looking one up by name reads only the first `71`. -/
def kfTable : EmitTable :=
  { name := "kf", logRows := kfLog
    columns :=
      [.preprocessedIndex "i",
       pre kfRowsN "live" fun t => b2n (t < kfLive),
       pre kfRowsN "pp" fun t => if t < kfLive then t / 24 else 0,
       pre kfRowsN "fst" fun t => b2n (t < kfLive && t % 24 == 0),
       pre kfRowsN "lst" fun t => b2n (t < kfLive && t % 24 == 23),
       pre kfRowsN "nfst" fun t => b2n (t < kfLive && t % 24 != 0),
       pre kfRowsN "nlst" fun t => b2n (t < kfLive && t % 24 != 23)] ++
      ((List.range 64).map fun z => pre kfRowsN (rcCol z) fun t => if t < kfLive then rcBit (t % 24) z else 0) ++
      kfBitCols.map .committed }

def kpTable (name : String) : EmitTable :=
  { name := name, logRows := kpLog
    columns := [.preprocessedIndex "i", pre kpRowsN "wl" fun r => b2n (r < kpLive && r % 64 < 50)] ++
      (List.range 32).map fun j => .committed (pbCol j) }

def kpinTable : EmitTable := kpTable "kpin"
def kpoutTable : EmitTable := kpTable "kpout"

/-! ## Gates -/

def kfLiveGate (name : String) (e : EmitExpr) : EmitPolyGate := gate name "kf" (.mul [c "live", e])

def kfParGate (x z : Nat) : EmitPolyGate :=
  kfLiveGate s!"kf_c{x}z{z}" (.sub (.col (cCol x z)) (parK x z))

def kfDGate (x z : Nat) : EmitPolyGate :=
  kfLiveGate s!"kf_d{x}z{z}"
    (.sub (.col (dCol x z)) (xor2K (.col (cCol ((x + 4) % 5) z)) (.col (cCol ((x + 1) % 5) ((z + 63) % 64)))))

def kfOutGate (n : Nat) : EmitPolyGate :=
  kfLiveGate s!"kf_out{n}" (.sub (.col (oCol n)) (outK (n / 64) (n % 64)))

def kfGates : List EmitPolyGate :=
  boolGatesOf "kf" kfBitCols ++
  ((List.range 5).flatMap fun x => (List.range 64).map fun z => kfParGate x z) ++
  ((List.range 5).flatMap fun x => (List.range 64).map fun z => kfDGate x z) ++
  (List.range 1600).map kfOutGate ++
  boolGatesOf "kpin" ((List.range 32).map pbCol) ++
  boolGatesOf "kpout" ((List.range 32).map pbCol)

/-! ## Buses -/

def term (op tbl : String) (mult : EmitExpr) (tup : List EmitExpr) : EmitLinMemTerm :=
  { op := op, table := tbl, multiplicity := mult, tuple := tup }

def kfChainBus : EmitLinMemBus :=
  { name := "kf_chain"
    terms := [
      term "push" "kf" (c "nlst") (.add [c "i", k 1] :: (List.range 50).map (wordK oCol)),
      term "pop" "kf" (c "nfst") (c "i" :: (List.range 50).map (wordK aCol))] }

def kfBitBus (name src dst : String) : EmitLinMemBus :=
  { name := name
    terms := term "push" src (k 1) [c "i", c "bit"] ::
      (List.range 32).map fun j => term "pop" dst (k 1) [.add [.mul [k 32, c "i"], k j], .col (pbCol j)] }

def kfBinBus : EmitLinMemBus := kfBitBus "kf_bin" "kin" "kpin"
def kfBoutBus : EmitLinMemBus := kfBitBus "kf_bout" "kout" "kpout"

def kfWinBus : EmitLinMemBus :=
  { name := "kf_win"
    terms := term "push" "kpin" (c "wl") [c "i", packK] ::
      (List.range 50).map fun w => term "pop" "kf" (c "fst") [.add [.mul [k 64, c "pp"], k w], wordK aCol w] }

def kfWoutBus : EmitLinMemBus :=
  { name := "kf_wout"
    terms := term "pop" "kpout" (c "wl") [c "i", packK] ::
      (List.range 50).map fun w => term "push" "kf" (c "lst") [.add [.mul [k 64, c "pp"], k w], wordK oCol w] }

def kfBuses : List EmitLinMemBus := [kfChainBus, kfBinBus, kfBoutBus, kfWinBus, kfWoutBus]

/-! ## The descriptor -/

def mlDsa65DescriptorK : CanonicalDescriptor :=
  { tables := mlDsa65Descriptor.tables ++ [kfTable, kpinTable, kpoutTable]
    polyGates := mlDsa65Descriptor.polyGates ++ kfGates
    logupPulls := mlDsa65Descriptor.logupPulls
    linmemBuses := mlDsa65Descriptor.linmemBuses ++ kfBuses
    beforeBounds := mlDsa65Descriptor.beforeBounds
    keccakCalls := [] }

/-- The pinned ML-DSA-65 verification descriptor is the one with Keccak-f inside. -/
def mlDsaEmittedDescriptors : List (String × CanonicalDescriptor) :=
  [("mldsa65_verify", mlDsa65DescriptorK)]

end Dsig.Emit.MlDsa
