import Dsig.Emit.P256.Spec
import Dsig.Emit.P256.Fold

/-! # The ECDSA verification descriptor

`ecdsaDescriptor c` proves, for public `e` and `Q = (qx, qy)`, knowledge of `(r, s)` with
`ecdsaVerify C K Q e r s` (`Ecdsa/Sound`). Two tables.

## `ec`: one affine point addition `P3 = P1 + P2` per row (`2K` rows)

A point is `(inf, x, y)`: a flag and two numbers of `L` limbs, known only modulo `p`.

* Row `0` computes `G + Q`: `P1 = G` (constants), `P2 = Q` (public columns).
* Row `2k + 1` is the addition for scalar bit `K - 1 - k`: `P1` is the accumulator and `P2` the
  table entry chosen by the one-hot bits `so sg sq sgq` among `O`, `G`, `Q`, `G + Q`. `G + Q`
  is read from row `0` by the LogUp pull `ec_gq`.
* Row `2k` (`k ≥ 1`) is a doubling: `P2 = P1`.

The prover picks the case of the group law with one-hot bits and each case is enforced:

* `fa`: `P1 = O`, `P3 = P2`.   `fb`: `P1 ≠ O`, `P2 = O`, `P3 = P1`.
* `fc`: both finite, `x1 ≡ x2`, `y1 + y2 ≡ 0`: `P3 = O`.
* `fd`: both finite, `x1 ≡ x2`, `y1 ≡ y2`: tangent, `inv · 2 y1 ≡ 1`, `lam · 2 y1 ≡ 3 x1² + a`.
* `fe`: both finite: chord, `inv · (x2 - x1) ≡ 1`, `lam · (x2 - x1) ≡ y2 - y1`.
* `fd`, `fe`: `lam² ≡ x1 + x2 + x3`, `lam · (x1 - x3) ≡ y1 + y3`.

Every congruence modulo `p` is a `Slot`: an identity over `ℤ` with a committed quotient
(`q0 .. q3`, offset by `offQ` so that it is a natural number; `kx`, `ky` for the two linear ones).
The explicit inverse `inv` makes the slope unique without using that `p` is prime.

The accumulator and the two scalars travel on the bus `ec_state`: row `r ≥ 1` pops
`(r, P1, ua, ub)` and pushes `(r + 1, P3, ua', ub')`, row `0` pushes the start `(1, O, 0, 0)`,
and `fin` pops `(2K, finite, x, y, u1, u2)`. `ua`, `ub` are the scalars accumulated so far, in
limbs of `UW` bits: an addition row adds its bit times the weight columns `wa*`.

## `fin`: the scalars (row `0`)

`s · w ≡ 1`, `e · w ≡ u1`, `xc · w ≡ u2 (mod n)`; `u1, u2 < n`; the final abscissa `xr ≡ xc
(mod p)`. `r` is not a column: it is `xc mod n`, so `x_R mod n = r` holds by definition and
`r · w ≡ u2`. `s` is used modulo `n` only, so it needs no range check.

## `key`: the canonical abscissa and the public key (row `0`)

`xc < p`, `xc ≠ 0` and `xc ≠ n` (so `r = xc mod n ≠ 0`, as `xc < p < 2n`); `qx, qy < p` and
`qy² ≡ qx³ + a qx + b (mod p)`. `xc` goes to `fin` on the bus `fin_xc`.
-/

namespace Dsig.Emit.P256

open Dsig.Piop Dsig.Ir

set_option autoImplicit false

structure ECfg where
  C : Curve
  /-- Scalar bits. The table `ec` has `2K = 2^logRows` rows. -/
  K : Nat
  logRows : Nat
  cfg : LimbCfg
  /-- Limbs of a field element or scalar. -/
  L : Nat
  /-- Limbs of a quotient. -/
  Lq : Nat
  /-- Carry bits of a product slot. -/
  cb : Nat
  /-- Carry bits of a linear slot. -/
  cbLin : Nat
  /-- Bits of the small quotients `kx`, `ky`, `kf`. -/
  kBits : Nat
  /-- Offset of `kx`, `ky`. -/
  offL : Nat
  /-- Bits per limb of the scalar accumulators on the bus. -/
  UW : Nat
  /-- Limbs of the quotients `q0 .. q3` of `ec`. -/
  LqE : Nat := Lq
  /-- `ec`'s numbers and carry digits are limbs range-checked by LogUp pulls into the table
  `rng` of `2^W` rows, not bit columns. -/
  pull : Bool := false
  /-- `ec`'s product slots fold their high coefficients by `foldPos`, `foldNeg` (`Fold.lean`). -/
  fold : Bool := false
  foldPos : List (List Nat) := []
  foldNeg : List (List Nat) := []
  /-- Carry bits of a product slot of `fin` and `key`. -/
  cbFK : Nat := cb
  /-- Carry bits of a linear slot of `fin` and `key`. -/
  cbLinFK : Nat := cbLin
  /-- `ec` reads `Q` from `key` row `0` by the pull `ec_key` into committed limbs, instead of
  holding it in public columns on every row. -/
  keyPull : Bool := false
  /-- With `pull`: one pull `rng` whose source terms are all of `ec`'s range-checked columns,
  balanced against one multiplicity column `m`, instead of one pull and one multiplicity per
  column. -/
  sharedRng : Bool := false
  /-- Commit `(qx, qy, e)` on `key` and `fin` instead of exposing them as public columns, and add
  a zero preprocessed column `z0` for linking via an `EmitEvalCheck`. -/
  committedInterface : Bool := false

def eqG (name tbl : String) (a b : EmitExpr) : EmitPolyGate := { name, table := tbl, expr := .sub a b }

namespace ECfg

variable (c : ECfg)

def B : Nat := c.cfg.B
def rows : Nat := 1 <<< c.logRows
def nbits : Nat := c.cfg.W * c.L
def qbits : Nat := c.cfg.W * c.Lq
/-- Limbs of a scalar accumulator. -/
def UL : Nat := (c.nbits + c.UW - 1) / c.UW
def offQ : Nat := c.B ^ c.Lq / 2
def qbitsE : Nat := c.cfg.W * c.LqE
def offQE : Nat := c.B ^ c.LqE / 2
/-- Bits per carry digit of `ec`'s slots. -/
def ecDig : Nat := if c.pull then c.cfg.W else 1

def num (nm : String) : PX := .num (limbCols nm c.L) (c.B - 1)
def numQ (nm : String) : PX := .num (limbCols nm c.Lq) (c.B - 1)
def numQE (nm : String) : PX := .num (limbCols nm c.LqE) (c.B - 1)
def constN (L x : Nat) : PX := .const (digits c.B L x)
def pP : PX := c.constN c.L c.C.p
def pN : PX := c.constN c.L c.C.n
def offP : PX := c.constN (c.L + c.Lq) (c.offQ * c.C.p)
def offPE : PX := c.constN (c.L + c.LqE) (c.offQE * c.C.p)
def offLP : PX := c.constN (c.L + 1) (c.offL * c.C.p)
def onePX : PX := .const [1]
def fl (nm : String) : SX := .v nm 1
def small (nm : String) : SX := .v (limbCol nm 0) (2 ^ c.kBits - 1)

/-! ### Table `ec` -/

def ecT : String := "ec"

def fDE : SX := .add (fl "fd") (fl "fe")
def fCD : SX := .add (fl "fc") (fl "fd")

/-- `lhs ≡ rhs (mod p)` with the quotient `q`: the identity
`lhs + offQE · p = rhs + q · p`, or, with `fold`, the same identity between the folded sides
(`pos · lhs + neg · rhs + offQE · p = neg · lhs + pos · rhs + q · p`), whose two folds of each
side are congruent to it (`fold_cg`). -/
def modSlot (name : String) (lhs rhs : PX) (q : String) : Slot :=
  if c.fold then
    { name
      lhs := .add (.add (.fold c.foldPos lhs) (.fold c.foldNeg rhs)) c.offPE
      rhs := .add (.add (.fold c.foldNeg lhs) (.fold c.foldPos rhs)) (.mul (c.numQE q) c.pP)
      cb := c.cb, cdig := c.ecDig }
  else
    { name, lhs := .add lhs c.offPE, rhs := .add rhs (.mul (c.numQE q) c.pP), cb := c.cb, cdig := c.ecDig }

def s0L : PX := .add (.scale (fl "fe") (.mul (c.num "inv") (c.num "x2")))
  (.scale (fl "fd") (.scale (.c 2) (.mul (c.num "inv") (c.num "y1"))))
def s0R : PX := .add (.scale (fl "fe") (.mul (c.num "inv") (c.num "x1"))) (.scale fDE onePX)
def s1L : PX := .add (.scale (fl "fe") (.add (.mul (c.num "lam") (c.num "x2")) (c.num "y1")))
  (.scale (fl "fd") (.scale (.c 2) (.mul (c.num "lam") (c.num "y1"))))
def s1R : PX := .add (.scale (fl "fe") (.add (.mul (c.num "lam") (c.num "x1")) (c.num "y2")))
  (.scale (fl "fd") (.add (.scale (.c 3) (.mul (c.num "x1") (c.num "x1"))) (c.constN c.L c.C.a)))
def s2L : PX := .scale fDE (.mul (c.num "lam") (c.num "lam"))
def s2R : PX := .scale fDE (.add (.add (c.num "x1") (c.num "x2")) (c.num "x3"))
def s3L : PX := .scale fDE (.mul (c.num "lam") (c.num "x1"))
def s3R : PX := .scale fDE (.add (.add (.mul (c.num "lam") (c.num "x3")) (c.num "y1")) (c.num "y3"))

def s0 : Slot := c.modSlot "s0" c.s0L c.s0R "q0"
def s1 : Slot := c.modSlot "s1" c.s1L c.s1R "q1"
def s2 : Slot := c.modSlot "s2" c.s2L c.s2R "q2"
def s3 : Slot := c.modSlot "s3" c.s3L c.s3R "q3"

def lx : Slot :=
  { name := "lx"
    lhs := .add (.scale fCD (c.num "x1")) c.offLP
    rhs := .add (.scale fCD (c.num "x2")) (.scale (c.small "kx") c.pP)
    cb := c.cbLin, cdig := c.ecDig }

def ly : Slot :=
  { name := "ly"
    lhs := .add (.add (.scale (fl "fc") (.add (c.num "y1") (c.num "y2"))) (.scale (fl "fd") (c.num "y1"))) c.offLP
    rhs := .add (.scale (fl "fd") (c.num "y2")) (.scale (c.small "ky") c.pP)
    cb := c.cbLin, cdig := c.ecDig }

def ecSlots : List Slot := [c.s0, c.s1, c.s2, c.s3, c.lx, c.ly]

/-- Numbers of `ec` committed as bits: `(name, limbs, bits)`. -/
def ecNums : List (String × Nat × Nat) :=
  [("lam", c.L, c.nbits), ("inv", c.L, c.nbits), ("x3", c.L, c.nbits), ("y3", c.L, c.nbits),
   ("q0", c.LqE, c.qbitsE), ("q1", c.LqE, c.qbitsE), ("q2", c.LqE, c.qbitsE), ("q3", c.LqE, c.qbitsE),
   ("kx", 1, c.kBits), ("ky", 1, c.kBits)]

def ecFlagCols : List String :=
  ["fa", "fb", "fc", "fd", "fe", "so", "sg", "sq", "sgq", "inf1", "inf2", "inf3", "gqinf"]

def ecBitCols : List String :=
  ecFlagCols ++ (if c.pull then [] else c.ecNums.flatMap (fun (nm, _, n) => bitCols nm n)) ++
  (if c.pull then [] else c.ecSlots.flatMap (slotCarryCols c.cfg))

/-- Carry digit columns committed as limbs (with `pull`). -/
def ecDigitCols : List String := if c.pull then c.ecSlots.flatMap (slotCarryCols c.cfg) else []

/-- Columns of `ec` range-checked to `[0, 2^W)` by a pull into `rng` (with `pull`): the limbs of
`ecNums` and the carry digits. -/
def ecRangeCols : List String :=
  if c.pull then c.ecNums.flatMap (fun (nm, l, _) => limbCols nm l) ++ c.ecDigitCols else []

def uaCols (nm : String) : List String := (List.range c.UL).map fun j => s!"{nm}{j}"

def ecValueCols : List String :=
  c.ecNums.flatMap (fun (nm, l, _) => limbCols nm l) ++
  limbCols "x1" c.L ++ limbCols "y1" c.L ++ limbCols "x2" c.L ++ limbCols "y2" c.L ++
  limbCols "gqx" c.L ++ limbCols "gqy" c.L ++ ["gqm"] ++
  c.uaCols "ua" ++ c.uaCols "ub" ++ c.uaCols "uan" ++ c.uaCols "ubn"

/-- Scalar bit handled by row `r` (an addition row). -/
def bitOf (r : Nat) : Nat := c.K - 1 - (r - 1) / 2

/-- Weight of row `r`'s scalar bit in accumulator limb `j`. -/
def waVal (j r : Nat) : Nat :=
  if r % 2 = 1 ∧ c.bitOf r / c.UW = j then 2 ^ (c.bitOf r % c.UW) else 0

def pre (name : String) (f : Nat → Nat) : EmitColumn :=
  .preprocessedValues name ((List.range c.rows).map f)

def ecPreCols : List EmitColumn :=
  [.preprocessedIndex "i",
   c.pre "kd" (fun r => if 2 ≤ r ∧ r % 2 = 0 then 1 else 0),
   c.pre "ka" (fun r => if r % 2 = 1 then 1 else 0),
   c.pre "kg" (fun r => if r = 0 then 1 else 0),
   c.pre "chl" (fun r => if 1 ≤ r then 1 else 0)] ++
  (List.range c.UL).map fun j => c.pre s!"wa{j}" (c.waVal j)

/-- The limbs of `Q` on a row of `ec`: public, or (with `keyPull`) committed and pulled from `key`. -/
def ecQCols : List String := limbCols "qx" c.L ++ limbCols "qy" c.L

def ecPubCols : List String := if c.keyPull then [] else c.ecQCols

def ecTable : EmitTable :=
  { name := ecT, logRows := c.logRows
    columns := c.ecPreCols ++ c.ecPubCols.map .pubCol ++
      (c.ecValueCols ++ c.ecDigitCols ++ c.ecBitCols ++ (if c.keyPull then c.ecQCols else [])).map .committed }

def col (s : String) : EmitExpr := .col s
def lc (nm : String) (i : Nat) : EmitExpr := .col (limbCol nm i)

def flagGates : List EmitPolyGate :=
  [eqG "f_one" ecT (.add [col "fa", col "fb", col "fc", col "fd", col "fe"]) (.const 1),
   eqG "f_a" ecT (col "fa") (.mul [col "fa", col "inf1"]),
   { name := "f_b1", table := ecT, expr := .mul [col "fb", col "inf1"] },
   eqG "f_b2" ecT (col "fb") (.mul [col "fb", col "inf2"]),
   { name := "f_c1", table := ecT, expr := .mul [.add [col "fc", col "fd", col "fe"], col "inf1"] },
   { name := "f_c2", table := ecT, expr := .mul [.add [col "fc", col "fd", col "fe"], col "inf2"] },
   eqG "f_inf3" ecT (col "inf3") (.add [.mul [col "fa", col "inf2"], col "fc"]),
   { name := "s_one", table := ecT,
     expr := .mul [col "ka", .sub (.add [col "so", col "sg", col "sq", col "sgq"]) (.const 1)] },
   { name := "g1_inf", table := ecT, expr := .mul [col "kg", col "inf1"] },
   eqG "p2_inf" ecT (col "inf2")
     (.add [.mul [col "kd", col "inf1"], .mul [col "ka", .add [col "so", .mul [col "sgq", col "gqinf"]]]])]

/-- Row `0` has `P1 = G`. -/
def g1Gates : List EmitPolyGate :=
  (List.range c.L).flatMap fun i =>
    [{ name := s!"g1x_{i}", table := ecT,
       expr := .mul [col "kg", .sub (lc "x1" i) (.const ((digits c.B c.L c.C.gx).getD i 0))] },
     { name := s!"g1y_{i}", table := ecT,
       expr := .mul [col "kg", .sub (lc "y1" i) (.const ((digits c.B c.L c.C.gy).getD i 0))] }]

/-- Limb `i` of a coordinate of `P2`: `P1` on a doubling row, the selected entry on an addition
row, `Q` on row `0`. -/
def p2Expr (own : String) (g : Nat) (q gq : String) (i : Nat) : EmitExpr :=
  .add [.mul [col "kd", lc own i],
    .mul [col "ka", .add [.mul [col "sg", .const g], .mul [col "sq", lc q i], .mul [col "sgq", lc gq i]]],
    .mul [col "kg", lc q i]]

def p2Gates : List EmitPolyGate :=
  (List.range c.L).flatMap fun i =>
    [eqG s!"p2x_{i}" ecT (lc "x2" i) (p2Expr "x1" ((digits c.B c.L c.C.gx).getD i 0) "qx" "gqx" i),
     eqG s!"p2y_{i}" ecT (lc "y2" i) (p2Expr "y1" ((digits c.B c.L c.C.gy).getD i 0) "qy" "gqy" i)]

/-- `fa`: `P3 = P2`; `fb`: `P3 = P1`. -/
def cpGates : List EmitPolyGate :=
  (List.range c.L).flatMap fun i =>
    [eqG s!"cpx_{i}" ecT (.mul [.add [col "fa", col "fb"], lc "x3" i])
       (.add [.mul [col "fa", lc "x2" i], .mul [col "fb", lc "x1" i]]),
     eqG s!"cpy_{i}" ecT (.mul [.add [col "fa", col "fb"], lc "y3" i])
       (.add [.mul [col "fa", lc "y2" i], .mul [col "fb", lc "y1" i]])]

def accGates : List EmitPolyGate :=
  (List.range c.UL).flatMap fun j =>
    [eqG s!"acc_a{j}" ecT (col s!"uan{j}")
       (.add [col s!"ua{j}", .mul [.add [col "sg", col "sgq"], col s!"wa{j}"]]),
     eqG s!"acc_b{j}" ecT (col s!"ubn{j}")
       (.add [col s!"ub{j}", .mul [.add [col "sq", col "sgq"], col s!"wa{j}"]])]

def numGates (tbl : String) (nums : List (String × Nat × Nat)) : List EmitPolyGate :=
  nums.flatMap fun (nm, l, n) => packGates c.cfg.W tbl nm l n

def ecGates : List EmitPolyGate :=
  boolGates ecT c.ecBitCols ++ (if c.pull then [] else c.numGates ecT c.ecNums) ++ flagGates ++
  c.g1Gates ++ c.p2Gates ++
  c.cpGates ++ c.accGates ++ c.ecSlots.flatMap (slotGates c.cfg ecT)

/-! ### Table `fin` -/

def finT : String := "fin"

def n1 : Slot :=
  { name := "n1", lhs := .mul (c.num "s") (c.num "w"), rhs := .add onePX (.mul (c.numQ "qa") c.pN), cb := c.cbFK }

def n2 : Slot :=
  { name := "n2", lhs := .mul (c.num "e") (c.num "w")
    rhs := .add (c.num "u1") (.mul (c.numQ "qb") c.pN), cb := c.cbFK }

def n3 : Slot :=
  { name := "n3", lhs := .mul (c.num "xc") (c.num "w")
    rhs := .add (c.num "u2") (.mul (c.numQ "qc") c.pN), cb := c.cbFK }

/-- `x + z + 1 = m`. -/
def ltSlot (name x z : String) (m : PX) : Slot :=
  { name, lhs := .add (.add (c.num x) (c.num z)) onePX, rhs := m, cb := c.cbLinFK }

/-- The accumulator's abscissa `xr` is `xc` modulo `p`. -/
def fx : Slot :=
  { name := "fx", lhs := c.num "xr", rhs := .add (c.num "xc") (.scale (c.small "kf") c.pP), cb := c.cbLinFK }

def finSlots : List Slot :=
  [c.n1, c.n2, c.n3, c.ltSlot "ru1" "u1" "zu1" c.pN, c.ltSlot "ru2" "u2" "zu2" c.pN, c.fx]

def finNums : List (String × Nat × Nat) :=
  (["s", "w", "u1", "u2", "zu1", "zu2"].map fun nm => (nm, c.L, c.nbits)) ++
  (["qa", "qb", "qc"].map fun nm => (nm, c.Lq, c.qbits)) ++ [("kf", 1, c.kBits)]

def finBitCols : List String :=
  c.finNums.flatMap (fun (nm, _, n) => bitCols nm n) ++ c.finSlots.flatMap (slotCarryCols c.cfg)

def finValueCols : List String :=
  c.finNums.flatMap (fun (nm, l, _) => limbCols nm l) ++ limbCols "xr" c.L ++ limbCols "yr" c.L ++
  limbCols "xc" c.L

def finPubCols : List String := limbCols "e" c.L

def finTable : EmitTable :=
  { name := finT, logRows := 1
    columns :=
      if c.committedInterface then
        [.preprocessedValues "live" [1, 0], .preprocessedValues "z0" [0, 0]] ++
          (c.finPubCols ++ c.finValueCols ++ c.finBitCols).map .committed
      else
        [.preprocessedValues "live" [1, 0]] ++ c.finPubCols.map .pubCol ++
          (c.finValueCols ++ c.finBitCols).map .committed }

def finGates : List EmitPolyGate :=
  boolGates finT c.finBitCols ++ c.numGates finT c.finNums ++ c.finSlots.flatMap (slotGates c.cfg finT)

/-! ### Table `key` -/

def keyT : String := "key"

/-- `t ≡ qx²`. -/
def c1 : Slot :=
  { name := "c1", lhs := .mul (c.num "qx") (c.num "qx")
    rhs := .add (c.num "t") (.mul (c.numQ "qd") c.pP), cb := c.cbFK }

/-- `qy² ≡ t · qx + a · qx + b`. -/
def c2 : Slot :=
  { name := "c2", lhs := .add (.mul (c.num "qy") (c.num "qy")) c.offP
    rhs := .add (.add (.add (.mul (c.num "t") (c.num "qx")) (.mul (c.constN c.L c.C.a) (c.num "qx")))
      (c.constN c.L c.C.b)) (.mul (c.numQ "qe") c.pP)
    cb := c.cbFK }

def keySlots : List Slot :=
  [c.ltSlot "rxc" "xc" "zxc" c.pP, c.ltSlot "rqx" "qx" "zqx" c.pP, c.ltSlot "rqy" "qy" "zqy" c.pP, c.c1, c.c2]

def keyNums : List (String × Nat × Nat) :=
  (["xc", "zxc", "t", "zqx", "zqy"].map fun nm => (nm, c.L, c.nbits)) ++
  (["qd", "qe"].map fun nm => (nm, c.Lq, c.qbits))

def keyBitCols : List String :=
  c.keyNums.flatMap (fun (nm, _, n) => bitCols nm n) ++ c.keySlots.flatMap (slotCarryCols c.cfg)

def keyValueCols : List String :=
  c.keyNums.flatMap (fun (nm, l, _) => limbCols nm l) ++ limbCols "nz" c.L ++ limbCols "nn" c.L

def keyPubCols : List String := limbCols "qx" c.L ++ limbCols "qy" c.L

def keyTable : EmitTable :=
  { name := keyT, logRows := 1
    columns :=
      if c.committedInterface then
        [.preprocessedValues "live" [1, 0], .preprocessedValues "z0" [0, 0]] ++
          (c.keyPubCols ++ c.keyValueCols ++ c.keyBitCols ++ (if c.keyPull then ["km"] else [])).map .committed
      else
        [.preprocessedValues "live" [1, 0]] ++ c.keyPubCols.map .pubCol ++
          (c.keyValueCols ++ c.keyBitCols ++ (if c.keyPull then ["km"] else [])).map .committed }

/-- `live · (Σ (xc_l{i} - m_i) · wit_l{i} - 1)`: on row `0`, `xc` differs from `m` in some limb. -/
def neGate (name wit : String) (m : Nat) : EmitPolyGate :=
  { name, table := keyT
    expr := .mul [col "live", .sub (elval 1 ((List.range c.L).map fun i =>
      .mul [.sub (lc "xc" i) (.const ((digits c.B c.L m).getD i 0)), lc wit i])) (.const 1)] }

def keyGates : List EmitPolyGate :=
  boolGates keyT c.keyBitCols ++ c.numGates keyT c.keyNums ++
  [c.neGate "xc_ne_0" "nz" 0, c.neGate "xc_ne_n" "nn" c.C.n] ++
  c.keySlots.flatMap (slotGates c.cfg keyT)

/-! ### Buses -/

/-- The bits of a scalar regrouped into accumulator limbs. -/
def packU (nm : String) : List EmitExpr :=
  (chunks c.UW c.nbits (bitCols nm c.nbits)).map fun ch => elval 2 (ch.map .col)

def zeros (n : Nat) : List EmitExpr := List.replicate n (.const 0)

/-- Row `0` starts the ladder at `(O, 0, 0)` with index `1`. -/
def stateSeed : EmitLinMemTerm :=
  { op := "push", table := ecT, multiplicity := col "kg"
    tuple := [.const 1, .const 1] ++ zeros c.L ++ zeros c.L ++ zeros c.UL ++ zeros c.UL }

/-- Row `r ≥ 1` takes its first input and accumulators. -/
def statePop : EmitLinMemTerm :=
  { op := "pop", table := ecT, multiplicity := col "chl"
    tuple := [col "i", col "inf1"] ++ (limbCols "x1" c.L ++ limbCols "y1" c.L ++ c.uaCols "ua" ++
      c.uaCols "ub").map .col }

/-- Row `r ≥ 1` hands its output and accumulators to row `r + 1`. -/
def statePush : EmitLinMemTerm :=
  { op := "push", table := ecT, multiplicity := col "chl"
    tuple := [.add [col "i", .const 1], col "inf3"] ++ (limbCols "x3" c.L ++ limbCols "y3" c.L ++
      c.uaCols "uan" ++ c.uaCols "ubn").map .col }

/-- `fin` takes the result of the last row and the bits of `u1`, `u2`. -/
def stateFin : EmitLinMemTerm :=
  { op := "pop", table := finT, multiplicity := col "live"
    tuple := [.const c.rows, .const 0] ++ (limbCols "xr" c.L ++ limbCols "yr" c.L).map .col ++
      c.packU "u1" ++ c.packU "u2" }

def stateBus : EmitLinMemBus :=
  { name := "ec_state", terms := [c.stateSeed, c.statePop, c.statePush, c.stateFin] }

/-- `fin` reads the canonical abscissa `xc` from `key`. -/
def xcPush : EmitLinMemTerm :=
  { op := "push", table := keyT, multiplicity := col "live", tuple := (limbCols "xc" c.L).map .col }

def xcPop : EmitLinMemTerm :=
  { op := "pop", table := finT, multiplicity := col "live", tuple := (limbCols "xc" c.L).map .col }

def xcBus : EmitLinMemBus := { name := "fin_xc", terms := [c.xcPush, c.xcPop] }

/-- Addition rows read `G + Q` from row `0`. -/
def gqPull : EmitLogUpPull :=
  { name := "ec_gq", source := ecT, target := ecT, selector := col "ka", multiplicity := "gqm"
    sourceTuple := [.const 1, col "gqinf"] ++ (limbCols "gqx" c.L ++ limbCols "gqy" c.L).map .col
    targetTuple := [col "kg", col "inf3"] ++ (limbCols "x3" c.L ++ limbCols "y3" c.L).map .col }

/-! ### Table `rng` (with `pull`) -/

def rngT : String := "rng"

/-- The multiplicity column of the pull of `k`. -/
def rngMult (k : String) : String := s!"m_{k}"

/-- `v` runs over `[0, 2^W)`; one multiplicity column per range-checked column of `ec`, or one
for all of them (`sharedRng`). -/
def rngTable : EmitTable :=
  { name := rngT, logRows := c.cfg.W
    columns := [.preprocessedIndex "v"] ++
      (if c.sharedRng then [.committed "m"] else c.ecRangeCols.map fun k => .committed (rngMult k)) }

/-- Every row of `ec` looks `k` up in `rng`. -/
def rngPull (k : String) : EmitLogUpPull :=
  { name := s!"rng_{k}", source := ecT, target := rngT, selector := .const 1, multiplicity := rngMult k
    sourceTuple := [col k], targetTuple := [col "v"] }

/-- One source term of the shared range pull: every row of `ec` looks `k` up. -/
def rngSrc (k : String) : EmitPullSource := { table := ecT, selector := .const 1, tuple := [col k] }

/-- The shared range pull over `k0 :: ks`. -/
def rngShared (k0 : String) (ks : List String) : EmitLogUpPull :=
  { name := "rng", source := ecT, target := rngT, selector := .const 1, multiplicity := "m"
    sourceTuple := [col k0], targetTuple := [col "v"], extraSources := ks.map rngSrc }

/-- The range pulls of `ec`: one per column, or one shared by all (`sharedRng`). -/
def rangePulls : List EmitLogUpPull :=
  if c.sharedRng then
    match c.ecRangeCols with
    | [] => []
    | k0 :: ks => [rngShared k0 ks]
  else c.ecRangeCols.map rngPull

/-- With `keyPull`: every row of `ec` reads `Q` from row `0` of `key` (`live = 1` there, `0` on
row `1`). -/
def keyPullE : EmitLogUpPull :=
  { name := "ec_key", source := ecT, target := keyT, selector := .const 1, multiplicity := "km"
    sourceTuple := .const 1 :: c.ecQCols.map .col
    targetTuple := col "live" :: (limbCols "qx" c.L ++ limbCols "qy" c.L).map .col }

end ECfg

def ecdsaDescriptor (c : ECfg) : CanonicalDescriptor :=
  { tables := [c.ecTable, c.finTable, c.keyTable] ++ (if c.pull then [c.rngTable] else [])
    polyGates := c.ecGates ++ c.finGates ++ c.keyGates
    logupPulls := c.gqPull :: (c.rangePulls ++ (if c.keyPull then [c.keyPullE] else []))
    linmemBuses := [c.stateBus, c.xcBus]
    beforeBounds := []
    keccakCalls := [] }

/-- P-256, 256-bit scalars: 512 rows of `ec`, 13-bit limbs. -/
def p256EcdsaCfg : ECfg :=
  { C := p256, K := 256, logRows := 9, cfg := cfg13, L := 20, Lq := 21, cb := 21, cbLin := 8, kBits := 6,
    offL := 20, UW := 52 }

def p256EcdsaDescriptor : CanonicalDescriptor := ecdsaDescriptor p256EcdsaCfg

#guard (validateDescriptor p256EcdsaDescriptor).isOk

/-- Byte limbs, 4-limb carry groups. -/
def cfg8 : LimbCfg := { W := 8, g := 4 }

/-- **Variant A**: P-256 over byte limbs aligned with `p = t^32 - t^28 + t^24 + t^12 - 1`
(`t = 2^8`). `ec`'s numbers and carry digits are range-checked by pulls into `rng` (256 rows),
its product slots fold their high coefficients by the Solinas matrix (`solinasCols`), so each
quotient is 3 limbs; `fin` and `key` (two rows each) keep bit columns. -/
def p256EcdsaCfgA : ECfg :=
  { C := p256, K := 256, logRows := 9, cfg := cfg8, L := 32, Lq := 33, cb := 24, cbLin := 16, kBits := 8,
    offL := 20, UW := 32, LqE := 3, pull := true, fold := true, cbFK := 15, cbLinFK := 10, keyPull := true,
    foldPos := (solinasCols 32 (p256Red 8)).1, foldNeg := (solinasCols 32 (p256Red 8)).2 }

def p256EcdsaDescriptorA : CanonicalDescriptor := ecdsaDescriptor p256EcdsaCfgA

#guard (validateDescriptor p256EcdsaDescriptorA).isOk

/-- Variant A with one shared range pull: the 270 range-checked columns of `ec` are source terms
of one pull into `rng`, against one multiplicity column. -/
def p256EcdsaCfgAShared : ECfg := { p256EcdsaCfgA with sharedRng := true }

def p256EcdsaDescriptorAShared : CanonicalDescriptor := ecdsaDescriptor p256EcdsaCfgAShared

#guard (validateDescriptor p256EcdsaDescriptorAShared).isOk

end Dsig.Emit.P256
