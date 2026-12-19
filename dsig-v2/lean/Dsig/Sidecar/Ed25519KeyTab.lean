import Dsig.Sidecar.Ed25519Key
import Dsig.Sidecar.Ed25519Run

/-!
# `Dsig.Sidecar.Ed25519KeyTab` — the epoch key table and the per-slot key copy that reads it

The key proof of the Ed25519 slot batch (`Dsig.Sidecar.Ed25519Slot`) adds `[r_j] A_j` per distinct
key. Here that work is split in two:

* **The table** (`table`, one copy a key, proved once an epoch when the key is first seen): the
  key's `A_enc` (public bits) decodes to `A` (RFC 8032 5.1.3, as `Ed25519Sig.row`), `A = [8] A'`
  for a committed curve point `A'`, `X([8] A) ≠ 0`, and the stored multiples
  `A_m = [2^{sp m}] A` (`m < 256 / sp`: at `sp = 64` `A_1, A_2, A_3`, 192 doublings in segments of `dps`), each affine.
  Its output is public: per key `A_enc` and the eight coordinates of `A_0 = A, A_1, A_2, A_3`.
* **The key copy** (`copy lam k`, one per key a slot): `2 k` rows, each a stored multiple whose
  coordinates the verifier pins to the table's values (no decode, no `[8]`, no small-order check),
  each with a `lam`-bit scalar; the rows are taken in pairs `p < k` with the tables
  `O, A_{2p}, A_{2p+1}, A_{2p} + A_{2p+1}`, and the ladder over the `lam` bits doubles once a bit
  and adds one table entry a pair (`segOps`). At `lam = 64`, `k = 2` a copy is one
  key: rows `A_0 .. A_3`, scalars `r_m`, `r = Σ_m 2^{64 m} r_m`, and the copy adds `[r] A`.
  Each key's limb check (`Ed25519Key.limb_sound`'s columns) reads its 256 scalar bits as four
  64-bit parts.

## Key copy slots (rows `r < 2 k`, pairs `p < k`, keys `j < nK = 2 k lam / 256`)

| slots | contents |
|---|---|
| `0` | the one |
| `1 + lam r ..` | the `lam` bits of row `r`'s scalar (key `j`'s 256 bits are `1 + 256 j ..`) |
| `fb + 3 r ..` | `x, y` (pinned) and `x y` of row `r` |
| `fb + 6 k + 4 p ..` | `A_{2p} + A_{2p+1}` (`X, Y, Z, T`) |
| `ab + 3 c ..` | the accumulator after `c` bits, `X, Y, Z`, `c < lam` |
| `ab + 3 lam ..` | the ladder's end, `X, Y, Z, T` |
| `cb ..` | `x_in, y_in, x_out, y_out` |
| `kb j ..` | key `j`'s limb check: `C_{ab}` (8), bits of `q` (146), of carries `0 .. 4` (81 each), packed `q_t`, carries, `r_m` |
-/

namespace Dsig.Sidecar.Ed25519KeyTab

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.FpOps Dsig.Curves.FieldProg Dsig.Curves.Edwards
open Dsig.Curves.Ladder Dsig.Curves.Verify
open Dsig.Sidecar.Ed25519 (slots onCurve eight inv)
open Dsig.Sidecar.Ed25519Sig (G tmul relProg chainProg)

set_option autoImplicit false

/-! ## The key copy -/

section Copy

variable (lam k : Nat)

def nG : Nat := 2 * k
/-- Keys a copy. -/
def nK : Nat := 2 * k * lam / 256
def zS (r : Nat) : List Nat := slots (1 + lam * r) lam
def fb : Nat := 1 + lam * nG k
def xR (r : Nat) : Nat := fb lam k + 3 * r
def yR (r : Nat) : Nat := fb lam k + 3 * r + 1
def tR (r : Nat) : Nat := fb lam k + 3 * r + 2
def rPt (r : Nat) : List Nat := [xR lam k r, yR lam k r, 0, tR lam k r]
def e3 (p : Nat) : List Nat := slots (fb lam k + 3 * nG k + 4 * p) 4
def ab : Nat := fb lam k + 3 * nG k + 4 * k
def acc (c : Nat) : List Nat := [ab lam k + 3 * c, ab lam k + 3 * c + 1, ab lam k + 3 * c + 2]
def qs (c : Nat) : List Nat := acc lam k c ++ [ab lam k + 3 * c + 2]
def fin : List Nat := slots (ab lam k + 3 * lam) 4
def cb : Nat := ab lam k + 3 * lam + 4
def xin : Nat := cb lam k
def yin : Nat := cb lam k + 1
def xout : Nat := cb lam k + 2
def yout : Nat := cb lam k + 3

/-- Key `j`'s limb check from `kb j`: the eight `C_{ab}`, the 144 bits of `q`, the 79 bits of each
carry `0 .. 4`. -/
def kb (j : Nat) : Nat := cb lam k + 4 + 547 * j
def cSlot (j a b : Nat) : Nat := kb lam k j + 4 * a + b
def qBits (j : Nat) : List Nat := slots (kb lam k j + 8) 144
def kapB (j m : Nat) : List Nat := slots (kb lam k j + 152 + 79 * m) 79
def qPart (j t : Nat) : List Nat := ((qBits lam k j).drop (64 * t)).take 64
/-- Bits `64 m .. 64 m + 63` of key `j`'s scalar `r = Σ_rows 2^{lam i} r_i`. -/
def rPart (j m : Nat) : List Nat := slots (1 + 256 * j + 64 * m) 64
def inSize : Nat := kb lam k (nK lam k)

/-- Words per scalar. -/
def nw : Nat := (lam + 63) / 64

/-- Pair `p`'s selection at bit `i`: words `2 (nw p + i / 64)` and `+ 1`, bit `i % 64`. -/
def pairBit (p i : Nat) : Nat × Nat × Nat :=
  (2 * (nw lam * p + i / 64), 2 * (nw lam * p + i / 64) + 1, i % 64)

/-- One table add at register base `n`: pick pair `p`'s entry by the bits `(sw, kw, b)` from the
table `e0 = O, e1, e2, e3` and add it to `q`. Output `[n + 27, n + 28, n + 30, n + 29]`. -/
def addStepOps (e0 e1 e2 e3 q : List Nat) (sw kw b n : Nat) : List FOp :=
  selBlock sw b e1 e0 ++ selBlock sw b e3 e2 ++ selBlock kw b [n + 4, n + 5, n + 6, n + 7] [n, n + 1, n + 2, n + 3] ++
    relocate (q ++ [n + 8, n + 9, n + 10, n + 11]) (n + 12) addProg

def addStepOut (n : Nat) : List Nat := [n + 27, n + 28, n + 30, n + 29]

/-- The adds of pairs `k - m .. k - 1` from `q` at base `n`; the ops and the result's registers. -/
def addsFrom (o : List Nat) (i : Nat) : Nat → List Nat → Nat → List FOp × List Nat
  | 0, q, _ => ([], q)
  | m + 1, q, n =>
    let p := k - (m + 1)
    let s := pairBit lam p i
    let r := addsFrom o i m (addStepOut n) (n + 31)
    (addStepOps o [12 * p, 12 * p + 1, 12 * p + 2, 12 * p + 3] [12 * p + 4, 12 * p + 5, 12 * p + 6, 12 * p + 7]
      [12 * p + 8, 12 * p + 9, 12 * p + 10, 12 * p + 11] q s.1 s.2.1 s.2.2 n ++ r.1, r.2)

/-- Segment `c` handles bit `i = lam - 1 - c`: one doubling, then one add a pair. Registers: `12 p ..`
pair `p`'s `A_{2p}, A_{2p+1}, A_{2p} + A_{2p+1}`, `12 k ..` the accumulator, `12 k + 4, 12 k + 5` the
constants `0, 1`; the doubling at `12 k + 6`. -/
def segOps (c : Nat) : List FOp × List Nat :=
  let n0 := 12 * k + 6
  let o := [12 * k + 4, 12 * k + 5, 12 * k + 5, 12 * k + 4]
  let a := addsFrom lam k o (lam - 1 - c) k [n0 + 10, n0 + 11, n0 + 13, n0 + 12] (n0 + 14)
  ([.const 0, .const 1] ++ relocate [12 * k, 12 * k + 1, 12 * k + 2, 12 * k + 3] n0 dblProg ++ a.1, a.2)

/-- Selection word `2 (nw p + j) + h` holds bits `64 j .. 64 j + 63` of row `2 p + h`'s scalar;
positions past `lam` read slot `0` (`pairBit`'s words). -/
def bit (w b : Nat) : Nat :=
  let r := 2 * (w / 2 / nw lam) + w % 2
  let j := w / 2 % nw lam
  if 64 * j + b < lam then 1 + lam * r + 64 * j + b else 0

/-! ### Gadgets -/

def bitSlots : List Nat :=
  (List.range (nG k)).flatMap (zS lam) ++
    (List.range (nK lam k)).flatMap fun j => qBits lam k j ++ (List.range 5).flatMap (kapB lam k j)

def sumG (p : Nat) : G :=
  .prog (rPt lam k (2 * p) ++ rPt lam k (2 * p + 1)) addProg
    [(23, fb lam k + 3 * nG k + 4 * p), (24, fb lam k + 3 * nG k + 4 * p + 1),
      (26, fb lam k + 3 * nG k + 4 * p + 2), (25, fb lam k + 3 * nG k + 4 * p + 3)] []

def q0 : List G :=
  [.lin [(ab lam k, 1)], .lin [(ab lam k + 1, 1), (0, -1)], .lin [(ab lam k + 2, 1), (0, -1)]]

def target (c : Nat) : List Nat := if c + 1 < lam then acc lam k (c + 1) else fin lam k

def tables : List Nat :=
  (List.range k).flatMap fun p => rPt lam k (2 * p) ++ rPt lam k (2 * p + 1) ++ e3 lam k p

def seg (c : Nat) : G :=
  .prog (tables lam k ++ qs lam k c) (segOps lam k c).1
    ((segOps lam k c).2.zip (target lam k c)) []

def chainG : G := .prog (fin lam k ++ [xin lam k, yin lam k, xout lam k, yout lam k]) chainProg [] [30, 32]

/-- `c 2^i` on the `i`-th of `bits`: the packed value of `bits`, times `c`, as terms. -/
def wt (bits : List Nat) (c : Nat) : List (Nat × Nat) := bits.mapIdx fun i s => (s, c * 2 ^ i)

/-- Column `m` of key `j`'s limb check, positive side: the `C_{ab}` with `a + b = m`, the carry in
(offset by `2^78`) and the constant `2^142 - 2^78`. Packed values enter as their bits. -/
def pos (j m : Nat) : List (Nat × Nat) :=
  (Ed25519Key.cPairs m).map (fun x => (cSlot lam k j x.1 x.2, 1)) ++
    (if m = 0 then [(0, 2 ^ 78)] else wt (kapB lam k j (m - 1)) 1) ++ [(0, 2 ^ 142 - 2 ^ 78)]

/-- Negative side: `q_t ℓ_u` with `t + u = m`, `r_m`, and `2^64` times the carry out. -/
def neg (j m : Nat) : List (Nat × Nat) :=
  (Ed25519Key.qPairs m).flatMap (fun x => wt (qPart lam k j x.1) (Ed25519Key.ellL.getD x.2 0)) ++
    (if m < 4 then wt (rPart j m) 1 else []) ++
    (if m < 5 then wt (kapB lam k j m) (2 ^ 64) else [(0, 2 ^ 64 * 2 ^ 78)])

def col (j m : Nat) : G :=
  .lin ((pos lam k j m).map (fun x => (x.1, Fin.ofNat p x.2)) ++
    (neg lam k j m).map (fun x => (x.1, -Fin.ofNat p x.2)))

def limbGadgets (j : Nat) : List G := (List.range 6).map (col lam k j)

def gadgets : List G :=
  (bitSlots lam k).map Gadget.bool ++
    (List.range (nG k)).map (fun r => tmul (xR lam k r) (yR lam k r) (tR lam k r)) ++
    (List.range k).map (sumG lam k) ++ q0 lam k ++ (List.range lam).map (seg lam k) ++ [chainG lam k] ++
    (List.range (nK lam k)).flatMap (limbGadgets lam k)

/-- The rows' pinned coordinates, `x, y` of each row. -/
def pinSlots : List Nat := (List.range (nG k)).flatMap fun r => [xR lam k r, yR lam k r]

/-- **One key copy**: no linked range, no public bits; the rows' coordinates are pinned as values. -/
def copy : QCircuit p := compile (bit lam) (gadgets lam k) (inSize lam k) (0, 0) []

end Copy

/-! ## The table copy (one key) -/

section Table

variable (sp dps : Nat)

/-- Stored multiples `A_m = [2^{sp m}] A`, `m < nm`. -/
def nm : Nat := 256 / sp
/-- Doubling segments: `sp (nm - 1) / dps`. -/
def nseg : Nat := sp * (nm sp - 1) / dps
def tEnc : List Nat := slots 1 256
def tExtra : List Nat := slots 257 254
def tXBits : List Nat := 256 :: tExtra
def tfb : Nat := 511
def txR : Nat := tfb
def tyR : Nat := tfb + 1
def txP : Nat := tfb + 2
def tyP : Nat := tfb + 3
def tx8 : Nat := tfb + 4
def ty8 : Nat := tfb + 5
def tz8 : Nat := tfb + 6
def ts8 : Nat := tfb + 7
def tsinv : Nat := tfb + 8
def ttR : Nat := tfb + 9
def tab : Nat := tfb + 10
/-- The accumulator after `c + 1` segments, `X, Y, Z`. -/
def tacc (c : Nat) : List Nat := [tab + 3 * c, tab + 3 * c + 1, tab + 3 * c + 2]
def tout : Nat := tab + 3 * nseg sp dps
/-- `A_m`'s affine `x, y`, `m = 1, 2, 3`. -/
def tX (m : Nat) : Nat := tout sp dps + 2 * (m - 1)
def tY (m : Nat) : Nat := tout sp dps + 2 * (m - 1) + 1
def tinSize : Nat := tout sp dps + 2 * (nm sp - 1)

/-- `dps` doublings from registers `0 .. 3`; output registers. -/
def dblsOps : Nat → List Nat → Nat → List FOp × List Nat
  | 0, q, _ => ([], q)
  | d + 1, q, n =>
    let r := dblsOps d [n + 10, n + 11, n + 13, n + 12] (n + 14)
    (relocate q n dblProg ++ r.1, r.2)

/-- Segment `c`: from `A` (extended, `c = 0`) or the previous accumulator. -/
def tsegIn (c : Nat) : List Nat := if c = 0 then [txR, tyR, 0, ttR] else tacc (c - 1) ++ [tab + 3 * (c - 1) + 2]

def tseg (c : Nat) : G :=
  let o := dblsOps dps [0, 1, 2, 3] 4
  .prog (tsegIn c) o.1 ((o.2.take 3).zip (tacc c)) []

/-- `A_m = (x, y)`: `X - x Z = 0`, `Y - y Z = 0` at the accumulator after `64 m` doublings. -/
def taff (m : Nat) : G :=
  let c := sp * m / dps - 1
  .prog [tab + 3 * c, tab + 3 * c + 2, tX sp dps m, tab + 3 * c + 1, tY sp dps m] relProg [] [6, 8]

def trow : List G :=
  [pack (tEnc.take 255) tyR, pack tXBits txR,
    LtTree.cmpGadget (tEnc.take 255) 8 p, LtTree.cmpGadget tXBits 8 p,
    onCurve txR tyR, onCurve txP tyP, tmul txR tyR ttR,
    .prog [txP, tyP] Strict.eightProg [(42, tx8), (43, ty8), (45, tz8)] [],
    .prog [tx8, tz8, txR, ty8, tyR] relProg [] [6, 8], eight txR tyR ts8, inv ts8 tsinv]

def tgadgets : List G :=
  (tEnc ++ tExtra).map Gadget.bool ++ trow ++ (List.range (nseg sp dps)).map (tseg dps) ++
    (List.range (nm sp - 1)).map (fun i => taff sp dps (i + 1))

/-- The table's `A_enc` bits are public; its coordinates `x_0, y_0, x_m, y_m` are pinned values. -/
def table : QCircuit p := compile (fun _ _ => 0) (tgadgets sp dps) (tinSize sp dps) (0, 0) tEnc

def tpinSlots : List Nat := [txR, tyR] ++ (List.range (nm sp - 1)).flatMap fun i => [tX sp dps (i + 1), tY sp dps (i + 1)]

end Table

/-! ## Run orders

Each copy's input vector is computed by a run order (`Dsig.Sidecar.Run`) from the slots the prover
sets: the key copy's scalar bits, rows' pinned `x, y`, chain values and limb region (`C`, the bits of
`q` and the carries); the table copy's `A_enc` bits, `A' = [8⁻¹] A` and the affine `A_1 .. A_3`. -/

section Orders

open Dsig.Sidecar.Run Dsig.Sidecar.Ed25519Run

variable (lam k : Nat)

def copyOrder : List (Step p) :=
  (List.range (nG k)).map (fun r => progOf (tmul (xR lam k r) (yR lam k r) (tR lam k r))) ++
    (List.range k).map (fun q => progOf (sumG lam k q)) ++
    [.lin [(ab lam k, 1)] (ab lam k) 1, .lin [(ab lam k + 1, 1), (0, -1)] (ab lam k + 1) 1,
      .lin [(ab lam k + 2, 1), (0, -1)] (ab lam k + 2) 1] ++
    (List.range lam).map (fun c => progOf (seg lam k c))

def copyStart : List Nat :=
  List.range (1 + lam * nG k) ++ pinSlots lam k ++ [xin lam k, yin lam k, xout lam k, yout lam k] ++
    slots (kb lam k 0) (inSize lam k - kb lam k 0)

def copyArtifact : ByteArray := Run.encode (bit lam) (inSize lam k) (copyStart lam k) (copyOrder lam k)

variable (sp dps : Nat)

def tableOrder : List (Step p) :=
  [.lin (linOf (pack (q := p) (tEnc.take 255) tyR)) tyR (-1), .hint (.edX dNat sqrtM1) [tyR, 256] [txR],
    .hint (.bits 255) [txR] tXBits, progOf (tmul txR tyR ttR),
    .prog [txP, tyP] Strict.eightProg [(42, tx8), (43, ty8), (45, tz8)], progOf (eight txR tyR ts8),
    .hint .inv [ts8] [tsinv]] ++
    (List.range (nseg sp dps)).map (fun c => progOf (tseg dps c))

def tableStart : List Nat := List.range 257 ++ [txP, tyP] ++ slots (tout sp dps) (2 * (nm sp - 1))

def tableArtifact : ByteArray := Run.encode (fun _ _ => 0) (tinSize sp dps) (tableStart sp dps) (tableOrder sp dps)

end Orders

#guard Run.stepsOk (Run.insAll 0 (copyStart 64 2)) (copyOrder 64 2)
#guard Run.knownAfter (Run.insAll 0 (copyStart 64 2)) (copyOrder 64 2) == 2 ^ inSize 64 2 - 1
#guard Run.stepsOk (Run.insAll 0 (copyStart 32 4)) (copyOrder 32 4)
#guard Run.knownAfter (Run.insAll 0 (copyStart 32 4)) (copyOrder 32 4) == 2 ^ inSize 32 4 - 1
#guard Run.stepsOk (Run.insAll 0 (tableStart 64 4)) (tableOrder 64 4)
#guard Run.knownAfter (Run.insAll 0 (tableStart 64 4)) (tableOrder 64 4) == 2 ^ tinSize 64 4 - 1
#guard Run.stepsOk (Run.insAll 0 (tableStart 32 4)) (tableOrder 32 4)
#guard Run.knownAfter (Run.insAll 0 (tableStart 32 4)) (tableOrder 32 4) == 2 ^ tinSize 32 4 - 1

#guard (copy 64 2).layers.map (fun l => l.wires.length) == [1624, 968, 711, 706, 450, 1]
#guard inSize 64 2 == 1024 ∧ (copy 64 2).lgStride 0 == 10
#guard (copy 32 4).layers.map (fun l => l.wires.length) == [1416, 744, 615, 610, 482, 482, 354, 354, 226, 1]
#guard inSize 32 4 == 948 ∧ (copy 32 4).lgStride 0 == 10
#guard (table 64 4).layers.map (fun l => l.wires.length) == [866, 606, 479, 415, 383, 355, 347, 1]
#guard tinSize 64 4 == 671 ∧ (table 64 4).lgStride 0 == 10
#eval ((table 32 4).layers.map (fun l => l.wires.length), tinSize 32 4, (table 32 4).lgStride 0)

end Dsig.Sidecar.Ed25519KeyTab
