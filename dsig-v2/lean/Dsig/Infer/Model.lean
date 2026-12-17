import Dsig.Infer.Compile

/-! # `Dsig.Infer.Model`: one token of a Bonsai-shaped model as an integer program

`stepProg cfg seed` is the forward pass and the sampling rule of one token, for the layer stack
of `bonsai_model::BonsaiConfig` (Gated DeltaNet layers with a recurrent state, softmax attention
layers with a key and value cache, SwiGLU feed-forward blocks, RMSNorm before each, rotated
ternary projections with group scales), in fixed point:

* The residual stream is saturated to 16 bits after every residual add. `normAct` is RMSNorm
  with an integer square root and one integer division, and saturates its output to 8 bits:
  the input of every projection is an 8-bit activation.
* A projection is one integer matrix: group scale times trit, composed with the sign flips and
  the blockwise Walsh-Hadamard rotation (`rotatedRow`), followed by a power-of-two rescale.
* SiLU, the sigmoid, softplus and `exp(-x)` are tables over a saturated `lutBits`-bit input
  (`Tables`), built with integer arithmetic only.
* The Gated DeltaNet state `S` is carried exactly: `S' = ⌊(α S + 2 u kᵀ) / 2^8⌋` with
  `u = ⌊β e / 2^8⌋` and `e = v - ⌊α S k⌋` saturated to 16 bits; `α ≤ 255 / 256`, so `|S| ≤ 2^23`
  is closed under the step.
* Attention keeps `ctx` key and value slots. A slot is written with `sel` under the one-hot
  position, unwritten slots are masked out of the softmax, and the softmax is
  `exp(-(max - score))` from the table, one division for the normaliser.
* Sampling is inverse-CDF over the same table: weights `exp(-(max - logit) invT)`, a draw
  `⌊draw Z / 2^32⌋` from the public 32-bit randomness of the step, and the token is the number
  of cumulative weights not above the draw.

The public inputs of a step are the one-hot token, the one-hot position and its mask, the draw,
the inverse temperature, and the state; the outputs are the next state and the token
(`Step.layout`). `Step.closed` checks that every state output stays inside the interval its
input declares, so a step's outputs are admissible inputs of the next step.

Weights are drawn by `lcg`, the generator of the node's synthetic model
(`bonsai_engine::fixtures::lcg`).
-/
namespace Dsig.Infer

set_option autoImplicit false

structure Cfg where
  d : Nat
  inter : Nat
  vocab : Nat
  /-- `true` is a Gated DeltaNet layer, `false` an attention layer. -/
  layers : List Bool
  /-- Gated DeltaNet heads and head width. -/
  heads : Nat
  hd : Nat
  convK : Nat
  /-- Attention query heads, key/value heads, head width, rotated dimensions. -/
  nh : Nat
  nkv : Nat
  ahd : Nat
  rot : Nat
  /-- Positions an attention layer can hold. -/
  ctx : Nat
  /-- Hadamard block and scale group, in columns. -/
  hblock : Nat
  group : Nat
  /-- Input bits of an activation table. -/
  lutBits : Nat
  deriving Repr

/-- The smallest stack with every operation. -/
def Cfg.nano : Cfg :=
  { d := 16, inter := 32, vocab := 16, layers := [true, false], heads := 2, hd := 4, convK := 4,
    nh := 2, nkv := 1, ahd := 4, rot := 2, ctx := 4, hblock := 8, group := 8, lutBits := 9 }

/-- The layer stack of `BonsaiConfig::tiny_test` at half its widths and a quarter of its
Gated DeltaNet head width: a model file a measurement can load. -/
def Cfg.small : Cfg :=
  { d := 128, inter := 256, vocab := 64, layers := [true, true, true, false], heads := 2, hd := 32,
    convK := 4, nh := 4, nkv := 2, ahd := 32, rot := 8, ctx := 8, hblock := 64, group := 64,
    lutBits := 9 }

/-- The layer stack and widths of `BonsaiConfig::tiny_test`. -/
def Cfg.tiny : Cfg :=
  { d := 256, inter := 512, vocab := 64, layers := [true, true, true, false], heads := 2, hd := 128,
    convK := 4, nh := 4, nkv := 2, ahd := 64, rot := 16, ctx := 16, hblock := 128, group := 128,
    lutBits := 9 }

/-! ## Tables, in integer arithmetic -/

namespace Fx

/-- Fixed point with 48 fractional bits. -/
def one : Int := 2 ^ 48

def mul (a b : Int) : Int := a * b / one
def div (a b : Int) : Int := a * one / b

/-- `exp(1 / 64)` by its Taylor series. -/
def expStep : Int :=
  let x := one / 64
  (List.range 12).foldr (fun (n : Nat) acc => one + mul x acc / (Int.ofNat n + 1)) one

/-- `exp(i / 64)` for `0 ≤ i`. -/
def expPos (i : Nat) : Int := (List.range i).foldl (fun acc _ => mul acc expStep) one

/-- `exp(x / 64)`. -/
def exp (x : Int) : Int := if 0 ≤ x then expPos x.toNat else div one (expPos (-x).toNat)

/-- `ln(1 + u)` for `0 ≤ u ≤ 1`, as `2 atanh(u / (2 + u))`. -/
def ln1p (u : Int) : Int :=
  let z := div u (2 * one + u)
  let z2 := mul z z
  let r := (List.range 24).foldl
    (fun (st : Int × Int) (n : Nat) => (st.1 + st.2 / (2 * Int.ofNat n + 1), mul st.2 z2)) (0, z)
  2 * r.1

end Fx

/-- Round a 48-bit fixed-point value times `s` to the nearest integer. -/
def roundFx (s : Int) (v : Int) : Int := (2 * s * v + Fx.one) / (2 * Fx.one)

/-- The tables of a model: index `i` stands for the input `(i - 2^(b-1)) / 64`. -/
structure Tables where
  silu : List Int
  sigmoid : List Int
  softplus : List Int
  expneg : List Int

def lutUnit : Int := 64

def mkTables (b : Nat) : Tables :=
  let n := 2 ^ b
  let half : Int := 2 ^ (b - 1)
  let xs : List Int := (List.range n).map fun (i : Nat) => Int.ofNat i - half
  -- `1 / (1 + exp(-x))`
  let sig := fun (x : Int) => Fx.div Fx.one (Fx.one + Fx.exp (-x))
  { -- `x sigmoid(x)` in units of `1 / 64`.
    silu := xs.map fun x => roundFx 1 (x * sig x)
    -- `256 sigmoid(x)`.
    sigmoid := xs.map fun x => roundFx 256 (sig x)
    -- `64 ln(1 + exp(x))`, as `max(x, 0) + ln(1 + exp(-|x|))`.
    softplus := xs.map fun x =>
      let u := Fx.exp (-(if 0 ≤ x then x else -x))
      (if 0 ≤ x then x else 0) + roundFx 64 (Fx.ln1p u)
    -- `255 exp(-i / 32)` for the index `i` itself: a decay below one, and a softmax weight.
    expneg := (List.range n).map fun (i : Nat) => roundFx 255 (Fx.exp (-(2 * Int.ofNat i))) }

/-! ## The program builder -/

structure PState where
  code : Array Instr := #[]
  bnds : Array Bnd := #[]
  tables : Array (List Int) := #[]
  rng : UInt64
  /-- Public inputs in program order: `(segment name, count)`. -/
  ins : Array (String × Nat) := #[]
  /-- Output segments in order. -/
  outs : Array (String × List Nat) := #[]
  /-- State pairs: the input registers of each state segment. -/
  stateIn : Array (String × List Nat) := #[]
  /-- In an unrolled block: the state registers the next step reads, by segment. A segment not
  yet written is zero (a fresh session). -/
  unroll : Bool := false
  carry : List (String × List Nat) := []
  zero : Nat := 0
  err : Option String := none

abbrev PB := StateM PState

namespace PB

def fail (msg : String) : PB Unit :=
  modify fun st => if st.err.isNone then { st with err := some msg } else st

def emit (i : Instr) : PB (List Nat) := do
  let st ← get
  let base := st.bnds.size
  match i.bounds st.tables.toList st.bnds with
  | some bs =>
    set { st with code := st.code.push i, bnds := st.bnds ++ bs.toArray }
    pure ((List.range bs.length).map (base + ·))
  | none =>
    fail s!"instruction {st.code.size} fails its static requirements: {repr i}"
    -- Keep register numbering consistent so later errors are not noise.
    set { (← get) with code := st.code.push i, bnds := st.bnds ++ (List.replicate i.width ((0 : Int), (0 : Int))).toArray }
    pure ((List.range i.width).map (base + ·))

def emit1 (i : Instr) : PB Nat := do
  let rs ← emit i
  pure (rs.headD 0)

def bound (r : Nat) : PB Bnd := do
  let st ← get
  pure (st.bnds.getD r (0, 0))

/-- `n` public inputs of segment `name`, each in `[lo, hi]`. -/
def inputs (name : String) (n : Nat) (lo hi : Int) : PB (List Nat) := do
  let rs ← (List.range n).mapM fun _ => emit1 (.input lo hi)
  modify fun st => { st with ins := st.ins.push (name, n) }
  pure rs

def output (name : String) (rs : List Nat) : PB Unit :=
  modify fun st => { st with outs := st.outs.push (name, rs) }

/-- The state of segment `name` at the start of a step. In a step program it is `n` public
inputs in `[lo, hi]`, which the next step is fed from the outputs of the same name. In an
unrolled block it is what the previous step wrote, or zero. -/
def stateInputs (name : String) (n : Nat) (lo hi : Int) : PB (List Nat) := do
  let st ← get
  if st.unroll then
    match st.carry.find? (·.1 == name) with
    | some (_, rs) => pure rs
    | none => pure (List.replicate n st.zero)
  else
    let rs ← inputs ("state:" ++ name) n lo hi
    modify fun st => { st with stateIn := st.stateIn.push ("state:" ++ name, rs) }
    pure rs

def stateOutput (name : String) (rs : List Nat) : PB Unit := do
  let st ← get
  if st.unroll then
    set { st with carry := (name, rs) :: st.carry.filter (·.1 != name) }
  else
    output ("state:" ++ name) rs

def table (t : List Int) : PB Nat :=
  modifyGet fun st => (st.tables.size, { st with tables := st.tables.push t })

def next : PB Nat := modifyGet fun st =>
  let s : UInt64 := st.rng * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat, { st with rng := s })

def const (c : Int) : PB Nat := emit1 (.const c)
def lin (ts : List (Int × Nat)) : PB Nat := emit1 (.matvec 1 ts.length (ts.map (·.1)) (ts.map (·.2)))
def matvec (rows : Nat) (m : List Int) (srcs : List Nat) : PB (List Nat) := emit (.matvec rows srcs.length m srcs)
def mul (a b : Nat) : PB Nat := emit1 (.mul a b)
def add (a b : Nat) : PB Nat := lin [(1, a), (1, b)]
def sub (a b : Nat) : PB Nat := lin [(1, a), (-1, b)]

/-- The least `w` in `1..7` with `P w`. -/
def least (P : Nat → Bool) : Nat := ((List.range 7).map (· + 1)).find? P |>.getD 7

def shr (a s : Nat) : PB Nat := do
  let b ← bound a
  let w := least fun w => decide (-(2 ^ (8 * w - 1) : Int) ≤ b.1 / 2 ^ s ∧ b.2 / 2 ^ s < 2 ^ (8 * w - 1))
  emit1 (.shr a s w)

/-- Saturate to `[lo, lo + 2^n - 1]`. -/
def clamp (a : Nat) (lo : Int) (n : Nat) : PB Nat := do
  let b ← bound a
  let hi := lo + 2 ^ n - 1
  let k := least fun k => decide (b.2 - hi ≤ 2 ^ (8 * k) ∧ lo - b.1 ≤ 2 ^ (8 * k))
  emit1 (.clamp a lo n k)

/-- Saturate to a signed `n`-bit integer. -/
def sat (a n : Nat) : PB Nat := clamp a (-(2 ^ (n - 1) : Int)) n

def isqrt (a : Nat) : PB Nat := do
  let b ← bound a
  emit1 (.isqrt a (least fun k => decide (b.2 < 2 ^ (16 * k))))

def divf (a b : Nat) : PB Nat := do
  let xb ← bound a
  let yb ← bound b
  let k := least fun k => decide (yb.2 ≤ 2 ^ (8 * k))
  let w := least fun w => decide (xb.2 / (if yb.1 ≤ 0 then 1 else yb.1) < 2 ^ (8 * w))
  emit1 (.divf a b w k)

def lut (t a : Nat) : PB Nat := emit1 (.lut t a)

/-- `f = 1` selects `a`, `f = 0` selects `b`, for a flag whose interval is inside `[0, 1]`. -/
def sel (f a b : Nat) : PB Nat := emit1 (.sel f a b)

end PB

open PB

/-! ## Weights -/

def log2 (n : Nat) : Nat := Nat.log2 n

/-- In-place Walsh-Hadamard butterflies on a block whose length is a power of two. -/
def fwht : Nat → List Int → List Int
  | 0, x => x
  | k + 1, x =>
    let a := fwht k (x.take (2 ^ k))
    let b := fwht k (x.drop (2 ^ k))
    List.zipWith (· + ·) a b ++ List.zipWith (· - ·) a b

def chunks {α : Type} (n : Nat) (xs : List α) : List (List α) :=
  if n = 0 then [] else (List.range ((xs.length + n - 1) / n)).map fun i => (xs.drop (i * n)).take n

/-- One row of a projection: `scaled` is group scale times trit, `signs` the sign flips. The
row applied to an activation `x` is `scaled · H (signs ⊙ x)` for the blockwise Hadamard `H`,
which is self-adjoint, so the row of the composed matrix is `signs ⊙ H scaled`. -/
def rotatedRow (block : Nat) (signs : List Int) (scaled : List Int) : List Int :=
  List.zipWith (· * ·) signs ((chunks block scaled).flatMap (fwht (log2 block)))

/-- A rotated ternary projection `cols -> rows` with fresh weights: the composed integer
matrix, row-major. -/
def projMatrix (cfg : Cfg) (rows cols : Nat) (signs : List Int) : PB (List Int) := do
  let mut m : Array Int := Array.mkEmpty (rows * cols)
  for _ in [0:rows] do
    let mut row : Array Int := Array.mkEmpty cols
    for _ in [0:(cols + cfg.group - 1) / cfg.group] do
      let mut trits : Array Int := #[]
      for _ in [0:cfg.group] do
        trits := trits.push ((((← next) % 3 : Nat) : Int) - 1)
      let scale : Int := 20 + (((← next) % 24 : Nat) : Int)
      row := row ++ trits.map (· * scale)
    m := m ++ (rotatedRow cfg.hblock signs (row.toList.take cols)).toArray
  pure m.toList

def freshSigns (n : Nat) : PB (List Int) :=
  (List.range n).mapM fun _ => do pure (if (← next) % 2 == 0 then (1 : Int) else -1)

/-! ## Blocks -/

structure Ctx where
  cfg : Cfg
  one : Nat
  tSilu : Nat
  tSigmoid : Nat
  tSoftplus : Nat
  tExpneg : Nat
  /-- Sign flips of the two activation widths. -/
  signsD : List Int
  signsI : List Int

/-- The table index of a value in units of `1 / 64`: saturate, then shift to `[0, 2^b)`. -/
def lutIndex (c : Ctx) (a : Nat) : PB Nat := do
  let s ← sat a c.cfg.lutBits
  lin [(1, s), (2 ^ (c.cfg.lutBits - 1), c.one)]

/-- A table applied to a value in units of `1 / 32` (the unit of projection outputs). -/
def act (c : Ctx) (t : Nat) (a : Nat) : PB Nat := do
  let a2 ← lin [(2, a)]
  lut t (← lutIndex c a2)

/-- RMSNorm with gains in units of `1 / 64`, output in units of `1 / 32` saturated to 8 bits. -/
def normAct (xs : List Nat) (gains : List Int) : PB (List Nat) := do
  let sq ← xs.mapM fun x => mul x x
  let ss ← lin (sq.map fun s => (1, s))
  let ms ← shr ss (log2 xs.length)
  let ms1 ← lin [(1, ms), (1, ← const 1)]
  let rms ← isqrt ms1
  let inv ← divf (← const (2 ^ 20)) rms
  (xs.zip gains).mapM fun (x, g) => do
    let xg ← lin [(g, x)]
    let y ← shr (← mul xg inv) 21
    sat y 8

def freshGains (n : Nat) : PB (List Int) :=
  (List.range n).mapM fun _ => do pure (56 + (((← next) % 16 : Nat) : Int))

/-- A projection of 8-bit activations, rescaled to units of `1 / 32`. -/
def project (c : Ctx) (rows : Nat) (signs : List Int) (xs : List Nat) : PB (List Nat) := do
  let m ← projMatrix c.cfg rows xs.length signs
  let ys ← matvec rows m xs
  let sh := 5 + (log2 (xs.length * c.cfg.hblock) + 1) / 2
  ys.mapM fun y => shr y sh

/-- Add a block's output to the residual stream and saturate to 16 bits. -/
def residual (xs ys : List Nat) : PB (List Nat) :=
  (xs.zip ys).mapM fun (x, y) => do sat (← add x y) 16

/-- SwiGLU: `down(silu(gate) ⊙ up)`. -/
def ffn (c : Ctx) (xs : List Nat) : PB (List Nat) := do
  let a ← normAct xs (← freshGains xs.length)
  let gu ← project c (2 * c.cfg.inter) c.signsD a
  let h ← ((gu.take c.cfg.inter).zip (gu.drop c.cfg.inter)).mapM fun (g, u) => do
    let gs ← act c c.tSilu g
    let uc ← sat u 8
    sat (← shr (← mul gs uc) 6) 8
  let y ← project c c.cfg.d c.signsI h
  residual xs y

/-- Unit-normalise a vector of table outputs: the result in units of `1 / 128`, 8 bits. -/
def unitNorm (xs : List Nat) : PB (List Nat) := do
  let sq ← xs.mapM fun x => mul x x
  let ss ← lin ((1, ← const 1) :: sq.map fun s => (1, s))
  let n ← isqrt ss
  let inv ← divf (← const (2 ^ 16)) n
  xs.mapM fun x => do sat (← shr (← mul x inv) 9) 8

/-- One Gated DeltaNet layer. State: the last `convK - 1` projected inputs of the causal
convolution, and the matrix `S` of each head. -/
def gdnLayer (c : Ctx) (l : Nat) (xs : List Nat) : PB (List Nat) := do
  let cfg := c.cfg
  let kdim := cfg.heads * cfg.hd
  let qkvDim := 3 * kdim
  let a ← normAct xs (← freshGains xs.length)
  let pz ← project c (qkvDim + kdim) c.signsD a
  let qkv ← (pz.take qkvDim).mapM fun r => sat r 12
  let z := pz.drop qkvDim
  -- Causal depthwise convolution over the last `convK` tokens, then SiLU.
  let tail ← stateInputs s!"gdn{l}.conv" ((cfg.convK - 1) * qkvDim) (-(2 ^ 11)) (2 ^ 11 - 1)
  let hist := tail ++ qkv
  stateOutput s!"gdn{l}.conv" (hist.drop qkvDim)
  let conv ← (List.range qkvDim).mapM fun ch => do
    let taps ← (List.range cfg.convK).mapM fun t => do
      let w : Int := (((← next) % 33 : Nat) : Int) - 16
      pure (w, hist.getD (t * qkvDim + ch) 0)
    act c c.tSilu (← shr (← lin taps) 5)
  let q := conv.take kdim
  let k := (conv.drop kdim).take kdim
  let v := conv.drop (2 * kdim)
  let mut core : List Nat := []
  for h in [0:cfg.heads] do
    let hs := fun (ys : List Nat) => (ys.drop (h * cfg.hd)).take cfg.hd
    let qn ← unitNorm (hs q)
    let kn ← unitNorm (hs k)
    -- Gates: decay `α = exp(-A softplus(a))` and write strength `β = sigmoid(b)`, units `1 / 256`.
    let gateRow := fun (_ : Unit) => a.mapM fun x => do
      pure ((((← next) % 5 : Nat) : Int) - 2, x)
    let aRaw ← lin (← gateRow ())
    let bRaw ← lin (← gateRow ())
    let sp ← act c c.tSoftplus (← shr aRaw 3)
    let aConst : Int := 4 + (((← next) % 8 : Nat) : Int)
    let alpha ← lut c.tExpneg (← clamp (← shr (← lin [(aConst, sp)]) 5) 0 cfg.lutBits)
    let beta ← act c c.tSigmoid (← shr bRaw 3)
    let sIn ← stateInputs s!"gdn{l}.S{h}" (cfg.hd * cfg.hd) (-(2 ^ 23)) (2 ^ 23)
    let row := fun (i : Nat) => (sIn.drop (i * cfg.hd)).take cfg.hd
    -- `e = v - ⌊α S k⌋`, `u = ⌊β e⌋`.
    let us ← ((List.range cfg.hd).zip (hs v)).mapM fun (i, vi) => do
      let sk ← lin (← ((row i).zip kn).mapM fun (s, kj) => do pure ((1 : Int), ← mul s kj))
      let pred ← shr (← mul alpha (← shr sk 7)) 8
      let e ← sat (← lin [(64, vi), (-1, pred)]) 16
      shr (← mul beta e) 8
    -- `S' = ⌊(α S + 2 u kᵀ) / 2^8⌋`.
    let mut sOut : Array Nat := #[]
    for i in [0:cfg.hd] do
      for j in [0:cfg.hd] do
        let aS ← mul alpha ((row i).getD j 0)
        let uk ← mul (us.getD i 0) (kn.getD j 0)
        sOut := sOut.push (← shr (← lin [(1, aS), (2, uk)]) 8)
    stateOutput s!"gdn{l}.S{h}" sOut.toList
    -- Readout `o = S' q`, then RMSNorm and the SiLU gate `z`.
    let o ← (List.range cfg.hd).mapM fun i => do
      let terms ← ((List.range cfg.hd).zip qn).mapM fun (j, qj) => do
        pure ((1 : Int), ← mul (sOut.getD (i * cfg.hd + j) 0) qj)
      sat (← shr (← lin terms) 13) 16
    let on ← normAct o (← freshGains cfg.hd)
    let gated ← (on.zip (hs z)).mapM fun (x, zi) => do
      sat (← shr (← mul x (← act c c.tSilu zi)) 6) 8
    core := core ++ gated
  let y ← project c cfg.d (c.signsD.take kdim) core
  residual xs y

/-- Rotation tables: `(cos, sin)` of `t π / 2^(i + 1)` in units of `1 / 127`, by integer
half-angle steps and a rotation per position. -/
def ropeTable (pairs ctx : Nat) : List (List (Int × Int)) :=
  let sc : Int := 2 ^ 30
  -- `cos` of `π / 2^(i + 1)`: `0` at `i = 0`, then `cos(x / 2) = √((1 + cos x) / 2)`.
  let cosOf := fun (i : Nat) => (List.range i).foldl (fun cs _ => (floorSqrt ((sc * (sc + cs) / 2).toNat) : Int)) 0
  (List.range ctx).map fun t =>
    (List.range pairs).map fun i =>
      let cs := cosOf i
      let sn : Int := floorSqrt (sc * sc - cs * cs).toNat
      let (cx, sx) := (List.range t).foldl (fun (p : Int × Int) _ => ((p.1 * cs - p.2 * sn) / sc, (p.2 * cs + p.1 * sn) / sc)) (sc, 0)
      ((127 * cx + sc / 2) / sc, (127 * sx + sc / 2) / sc)

/-- One attention layer. State: `ctx` key and value slots per key/value head. -/
def attnLayer (c : Ctx) (l : Nat) (xs pos mask : List Nat) : PB (List Nat) := do
  let cfg := c.cfg
  let qd := cfg.nh * cfg.ahd
  let kd := cfg.nkv * cfg.ahd
  let a ← normAct xs (← freshGains xs.length)
  let p ← project c (2 * qd + 2 * kd) c.signsD a
  let gate := (p.drop qd).take qd
  let half := cfg.rot / 2
  let table := ropeTable half cfg.ctx
  -- `cos` and `sin` of each rotated pair at this position.
  let cs ← (List.range half).mapM fun i => do
    let co ← lin ((List.range cfg.ctx).zip pos |>.map fun (t, o) => (((table.getD t []).getD i (0, 0)).1, o))
    let si ← lin ((List.range cfg.ctx).zip pos |>.map fun (t, o) => (((table.getD t []).getD i (0, 0)).2, o))
    pure (co, si)
  -- Per-head RMSNorm, then the rotation of the first `rot` coordinates.
  let rotate := fun (ys : List Nat) => do
    let n ← normAct ys (← freshGains cfg.ahd)
    let lo ← ((List.range half).zip cs).mapM fun (i, (co, si)) => do
      let x1 := n.getD i 0
      let x2 := n.getD (i + half) 0
      let r1 ← sat (← shr (← sub (← mul x1 co) (← mul x2 si)) 7) 8
      let r2 ← sat (← shr (← add (← mul x2 co) (← mul x1 si)) 7) 8
      pure (r1, r2)
    pure (lo.map (·.1) ++ lo.map (·.2) ++ n.drop cfg.rot)
  let heads := fun (ys : List Nat) (n : Nat) => (List.range n).map fun h => (ys.drop (h * cfg.ahd)).take cfg.ahd
  let q ← (heads (p.take qd) cfg.nh).mapM rotate
  let k ← (heads ((p.drop (2 * qd)).take kd) cfg.nkv).mapM rotate
  let v ← (p.drop (2 * qd + kd)).mapM fun r => sat r 8
  -- Write this position's key and value into their slot.
  let kIn ← stateInputs s!"attn{l}.K" (cfg.ctx * kd) (-128) 127
  let vIn ← stateInputs s!"attn{l}.V" (cfg.ctx * kd) (-128) 127
  let write := fun (old cur : List Nat) => ((List.range cfg.ctx).zip pos).flatMapM fun (t, o) =>
    ((List.range kd).zip cur).mapM fun (j, x) => sel o x (old.getD (t * kd + j) 0)
  let kNew ← write kIn k.flatten
  let vNew ← write vIn v
  stateOutput s!"attn{l}.K" kNew
  stateOutput s!"attn{l}.V" vNew
  let neg ← const (-(2 ^ 22))
  let mut outs : List Nat := []
  for h in [0:cfg.nh] do
    let g := h / (cfg.nh / cfg.nkv)
    let qh := q.getD h []
    -- Scores against every slot; unwritten slots get a score far below any real one.
    let scores ← ((List.range cfg.ctx).zip mask).mapM fun (t, mk) => do
      let s ← lin (← ((List.range cfg.ahd).zip qh).mapM fun (j, qj) => do
        pure ((1 : Int), ← mul qj (kNew.getD (t * kd + g * cfg.ahd + j) 0)))
      sel mk s neg
    let mx ← (scores.drop 1).foldlM (fun m s => do add m (← clamp (← sub s m) 0 24)) (scores.headD 0)
    let es ← scores.mapM fun s => do
      lut c.tExpneg (← clamp (← shr (← sub mx s) 6) 0 cfg.lutBits)
    let z ← lin ((1, c.one) :: es.map fun e => (1, e))
    let inv ← divf (← const (2 ^ 16)) z
    let ps ← es.mapM fun e => do shr (← mul e inv) 8
    let out ← (List.range cfg.ahd).mapM fun j => do
      let acc ← lin (← ((List.range cfg.ctx).zip ps).mapM fun (t, pt) => do
        pure ((1 : Int), ← mul pt (vNew.getD (t * kd + g * cfg.ahd + j) 0)))
      shr acc 8
    -- The output gate of the layer: `out ⊙ sigmoid(gate)`.
    let gated ← (out.zip ((gate.drop (h * cfg.ahd)).take cfg.ahd)).mapM fun (o, gt) => do
      sat (← shr (← mul o (← act c c.tSigmoid gt)) 8) 8
    outs := outs ++ gated
  let y ← project c cfg.d (c.signsD.take qd) outs
  residual xs y

/-- The sampling rule: the token of the logits `ls` under the public draw and inverse
temperature, and its one-hot vector. -/
def sample (c : Ctx) (ls : List Nat) (draw invT : Nat) : PB (Nat × List Nat) := do
  let mx ← (ls.drop 1).foldlM (fun m s => do add m (← clamp (← sub s m) 0 24)) (ls.headD 0)
  let es ← ls.mapM fun s => do
    lut c.tExpneg (← clamp (← shr (← mul (← sub mx s) invT) 8) 0 c.cfg.lutBits)
  -- Cumulative weights.
  let (cum, _) ← es.foldlM (fun (st : List Nat × Option Nat) e => do
    let s ← match st.2 with
      | some p => add p e
      | none => pure e
    pure (st.1 ++ [s], some s)) (([] : List Nat), (none : Option Nat))
  let z := cum.getLastD 0
  let d ← shr (← mul draw z) 32
  -- `ge_i = 1` when cumulative weight `i` is not above the draw. The token is their number, and
  -- entry `i` of its one-hot vector is `ge_{i-1} - ge_i` (`ge_{-1} = 1`).
  let ge ← cum.mapM fun ci => do clamp (← lin [(1, d), (-1, ci), (1, c.one)]) 0 1
  let tok ← lin (ge.map fun g => (1, g))
  let hot ← ((c.one :: ge).zip ge).mapM fun (p, g) => sub p g
  pure (tok, hot)

def mkCtx (cfg : Cfg) : PB Ctx := do
  let one ← const 1
  let tabs := mkTables cfg.lutBits
  pure
    { cfg, one
      tSilu := ← table tabs.silu
      tSigmoid := ← table tabs.sigmoid
      tSoftplus := ← table tabs.softplus
      tExpneg := ← table tabs.expneg
      signsD := ← freshSigns cfg.d
      signsI := ← freshSigns cfg.inter }

/-- The trunk of one token: embedding, every layer with its feed-forward block, the final norm
and the output projection. Returns the logits. Every call draws the same weights: the weight
stream restarts at `wseed`. -/
def trunk (c : Ctx) (wseed : UInt64) (tok pos mask : List Nat) : PB (List Nat) := do
  let cfg := c.cfg
  modify fun st => { st with rng := wseed }
  -- Embedding: one row per vocabulary entry, in units of `1 / 32`.
  let emb ← (List.range (cfg.d * cfg.vocab)).mapM fun _ => do pure ((((← next) % 129 : Nat) : Int) - 64)
  let mut xs ← matvec cfg.d emb tok
  for (isGdn, l) in cfg.layers.zip (List.range cfg.layers.length) do
    xs ← if isGdn then gdnLayer c l xs else attnLayer c l xs pos mask
    xs ← ffn c xs
  let a ← normAct xs (← freshGains cfg.d)
  project c cfg.vocab c.signsD a

structure Step where
  prog : Prog
  /-- Public input segments in order. -/
  ins : List (String × Nat)
  /-- Output segments in order. -/
  outs : List (String × Nat)
  /-- Every state output stays inside the interval its input declares. -/
  closed : Bool
  err : Option String

def stepBuild (cfg : Cfg) : PB Unit := do
  let c ← mkCtx cfg
  let wseed := (← get).rng
  let tok ← inputs "tok" cfg.vocab 0 1
  let pos ← inputs "pos" cfg.ctx 0 1
  let mask ← inputs "mask" cfg.ctx 0 1
  let draw ← inputs "draw" 1 0 (2 ^ 32 - 1)
  let invT ← inputs "invT" 1 0 1024
  let logits ← trunk c wseed tok pos mask
  let (t, _) ← sample c logits (draw.headD 0) (invT.headD 0)
  output "tok" [t]

def finish (st : PState) : Step :=
  let stateOuts := st.outs.toList.filter fun o => o.1.startsWith "state:"
  let closed := st.stateIn.toList.all fun (name, regs) =>
    match stateOuts.find? (·.1 == name) with
    | some (_, outs) =>
      outs.length == regs.length && (regs.zip outs).all fun (i, o) =>
        let bi := st.bnds.getD i (0, 0)
        let bo := st.bnds.getD o (0, 0)
        decide (bi.1 ≤ bo.1 ∧ bo.2 ≤ bi.2)
    | none => false
  { prog := { tables := st.tables.toList, code := st.code.toList, outs := st.outs.toList.flatMap (·.2) }
    ins := st.ins.toList
    outs := st.outs.toList.map fun o => (o.1, o.2.length)
    closed
    err := st.err }

/-- **One token**: public inputs the one-hot token `tok`, the one-hot position `pos` and its
mask (`mask[t] = 1` for `t ≤` the position), the `draw`, `invT` and the state; outputs the next
state and the sampled token `tok`. -/
def stepProg (cfg : Cfg) (seed : UInt64) : Step := finish ((stepBuild cfg).run { rng := seed }).2

/-- A block from a fresh session: `k ≥ 1` prompt tokens, then `n ≥ 1` sampled tokens. The step
is unrolled `k + n - 1` times with the state carried in registers, zero at the start; position
and mask are constants; the token fed at position `k + i` is the one sampled with draw `i`.
The sampling rule runs only where its token is used. -/
def blockBuild (cfg : Cfg) (k n : Nat) : PB Unit := do
  let c ← mkCtx cfg
  let wseed := (← get).rng
  let zr ← const 0
  modify fun st => { st with unroll := true, zero := zr }
  let invT ← inputs "invT" 1 0 1024
  let prompt ← inputs "prompt" (k * cfg.vocab) 0 1
  let draws ← inputs "draw" n 0 (2 ^ 32 - 1)
  unless decide (1 ≤ k ∧ 1 ≤ n ∧ k + n - 1 ≤ cfg.ctx) do fail "block does not fit the context"
  let mut hot : List Nat := []
  let mut toks : List Nat := []
  for t in [0:k + n - 1] do
    let tok := if t < k then (prompt.drop (t * cfg.vocab)).take cfg.vocab else hot
    let pos := (List.range cfg.ctx).map fun s => if s = t then c.one else zr
    let mask := (List.range cfg.ctx).map fun s => if s ≤ t then c.one else zr
    let logits ← trunk c wseed tok pos mask
    if k ≤ t + 1 then
      let (tk, h) ← sample c logits (draws.getD (t + 1 - k) 0) (invT.headD 0)
      hot := h
      toks := toks ++ [tk]
  output "tok" toks

/-- **A block of tokens**: public inputs `invT`, the `k` one-hot prompt tokens and the `n`
draws; outputs the `n` sampled tokens. -/
def blockProg (cfg : Cfg) (seed : UInt64) (k n : Nat) : Step :=
  let s := finish ((blockBuild cfg k n).run { rng := seed }).2
  { s with closed := true }

end Dsig.Infer
