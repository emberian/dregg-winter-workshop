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
  the blockwise Walsh-Hadamard rotation (`projMatrix`), followed by a power-of-two rescale.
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
the inverse temperature, and the state; the outputs are the next state, the token and its
one-hot vector. `Step.closed` checks that every state output stays inside the interval its
input declares, and the one-hot vector is saturated to `[0, 1]`, so a step's outputs are
admissible inputs of the next step: a block of tokens is the step's circuit instanced once per
position with those wires joined (`clear_infer::Model::block`).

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

/-- Registers, in order. -/
abbrev Regs := Array Nat

structure PState where
  code : Array Instr := #[]
  bnds : Array Bnd := #[]
  tables : Array (Array Int) := #[]
  tabs : Array TabInfo := #[]
  rng : UInt64
  /-- Public inputs in program order: `(segment name, count)`. -/
  ins : Array (String × Nat) := #[]
  /-- Output segments in order. -/
  outs : Array (String × Regs) := #[]
  /-- State pairs: the input registers of each state segment. -/
  stateIn : Array (String × Regs) := #[]
  err : Option String := none

abbrev PB := StateM PState

namespace PB

def fail (msg : String) : PB Unit :=
  modify fun st => if st.err.isNone then { st with err := some msg } else st

/-- Append `i`: the first register it defines. Its intervals are computed once, here. -/
def emit (i : Instr) : PB Nat := modifyGet fun st =>
  let base := st.bnds.size
  match i.bounds st.tabs st.bnds with
  | some bs => (base, { st with code := st.code.push i, bnds := st.bnds ++ bs })
  | none =>
    -- Keep register numbering consistent so later errors are not noise.
    (base, { st with
      err := st.err <|> some s!"instruction {st.code.size} fails its static requirements"
      code := st.code.push i
      bnds := st.bnds ++ Array.replicate i.width ((0 : Int), (0 : Int)) })

def bound (r : Nat) : PB Bnd := do
  let st ← get
  pure (st.bnds.getD r (0, 0))

/-- `n` public inputs of segment `name`, each in `[lo, hi]`. -/
def inputs (name : String) (n : Nat) (lo hi : Int) : PB Regs := do
  let mut rs : Regs := Array.mkEmpty n
  for _ in [0:n] do
    rs := rs.push (← emit (.input lo hi))
  modify fun st => { st with ins := st.ins.push (name, n) }
  pure rs

def output (name : String) (rs : Regs) : PB Unit :=
  modify fun st => { st with outs := st.outs.push (name, rs) }

/-- State inputs of segment `name`: the next step feeds them the outputs of the same name. -/
def stateInputs (name : String) (n : Nat) (lo hi : Int) : PB Regs := do
  let rs ← inputs ("state:" ++ name) n lo hi
  modify fun st => { st with stateIn := st.stateIn.push ("state:" ++ name, rs) }
  pure rs

def stateOutput (name : String) (rs : Regs) : PB Unit := output ("state:" ++ name) rs

def table (t : List Int) : PB Nat :=
  modifyGet fun st =>
    let a := t.toArray
    (st.tables.size, { st with tables := st.tables.push a, tabs := st.tabs.push (tabInfo a) })

def next : PB Nat := modifyGet fun st =>
  let s : UInt64 := st.rng * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat, { st with rng := s })

def const (c : Int) : PB Nat := emit (.const c)
def lin (ts : Array (Int × Nat)) : PB Nat := emit (.matvec 1 ts.size (ts.map (·.1)) (ts.map (·.2)))
def matvec (rows : Nat) (m : Array Int) (srcs : Regs) : PB Regs := do
  let base ← emit (.matvec rows srcs.size m srcs)
  pure (Array.ofFn fun (i : Fin rows) => base + i.val)
def mul (a b : Nat) : PB Nat := emit (.mul a b)
def add (a b : Nat) : PB Nat := lin #[(1, a), (1, b)]
def sub (a b : Nat) : PB Nat := lin #[(1, a), (-1, b)]

/-- The least `w` in `1..7` with `P w`. -/
def least (P : Nat → Bool) : Nat :=
  if P 1 then 1 else if P 2 then 2 else if P 3 then 3 else if P 4 then 4 else if P 5 then 5
  else if P 6 then 6 else 7

def shr (a s : Nat) : PB Nat := do
  let b ← bound a
  let lo := b.1 / 2 ^ s
  let hi := b.2 / 2 ^ s
  let w := least fun w => decide (-(2 ^ (8 * w - 1) : Int) ≤ lo ∧ hi < 2 ^ (8 * w - 1))
  emit (.shr a s w)

/-- Saturate to `[lo, lo + 2^n - 1]`. -/
def clamp (a : Nat) (lo : Int) (n : Nat) : PB Nat := do
  let b ← bound a
  let hi := lo + 2 ^ n - 1
  let k := least fun k => decide (b.2 - hi ≤ 2 ^ (8 * k) ∧ lo - b.1 ≤ 2 ^ (8 * k))
  emit (.clamp a lo n k)

/-- Saturate to a signed `n`-bit integer. -/
def sat (a n : Nat) : PB Nat := clamp a (-(2 ^ (n - 1) : Int)) n

def isqrt (a : Nat) : PB Nat := do
  let b ← bound a
  emit (.isqrt a (least fun k => decide (b.2 < 2 ^ (16 * k))))

def divf (a b : Nat) : PB Nat := do
  let xb ← bound a
  let yb ← bound b
  let k := least fun k => decide (yb.2 ≤ 2 ^ (8 * k))
  let q := xb.2 / (if yb.1 ≤ 0 then 1 else yb.1)
  let w := least fun w => decide (q < 2 ^ (8 * w))
  emit (.divf a b w k)

def lut (t a : Nat) : PB Nat := emit (.lut t a)

/-- `f = 1` selects `a`, `f = 0` selects `b`, for a flag whose interval is inside `[0, 1]`. -/
def sel (f a b : Nat) : PB Nat := emit (.sel f a b)

end PB

open PB

/-- `n` registers of `xs` from `lo`. -/
def slice (xs : Regs) (lo n : Nat) : Regs := xs.extract lo (lo + n)

/-! ## Weights -/

def log2 (n : Nat) : Nat := Nat.log2 n

/-- Walsh-Hadamard butterflies `(u, v) -> (u + v, u - v)`, in place, on each block of `block`
entries (a power of two): halves first, then the block. -/
def fwhtBlocks (block : Nat) (x : Array Int) : Array Int := Id.run do
  let mut a := x
  let mut half := 1
  while half < block do
    let mut base := 0
    while base < a.size do
      for j in [0:half] do
        let u := a.getD (base + j) 0
        let v := a.getD (base + j + half) 0
        a := a.set! (base + j) (u + v)
        a := a.set! (base + j + half) (u - v)
      base := base + 2 * half
    half := 2 * half
  return a

/-- A rotated ternary projection `cols -> rows` with fresh weights: the composed integer
matrix, row-major. A row is group scale times trit; applied to an activation `x` it is
`scaled · H (signs ⊙ x)` for the blockwise Hadamard `H`, which is self-adjoint, so the row of
the composed matrix is `signs ⊙ H scaled`. -/
def projMatrix (cfg : Cfg) (rows cols : Nat) (signs : Array Int) : PB (Array Int) := do
  unless cols % cfg.hblock == 0 && signs.size == cols do
    fail "a projection's width is not a whole number of Hadamard blocks, or its signs are not its width"
  let mut m : Array Int := Array.mkEmpty (rows * cols)
  for _ in [0:rows] do
    let mut row : Array Int := Array.mkEmpty (cols + cfg.group)
    for _ in [0:(cols + cfg.group - 1) / cfg.group] do
      let mut trits : Array Int := Array.mkEmpty cfg.group
      for _ in [0:cfg.group] do
        trits := trits.push ((((← next) % 3 : Nat) : Int) - 1)
      let scale : Int := 20 + (((← next) % 24 : Nat) : Int)
      for t in trits do
        row := row.push (t * scale)
    let r := fwhtBlocks cfg.hblock (row.extract 0 cols)
    for j in [0:cols] do
      m := m.push (signs.getD j 0 * r.getD j 0)
  pure m

def freshSigns (n : Nat) : PB (Array Int) := do
  let mut out : Array Int := Array.mkEmpty n
  for _ in [0:n] do
    out := out.push (if (← next) % 2 == 0 then (1 : Int) else -1)
  pure out

/-! ## Blocks -/

structure Ctx where
  cfg : Cfg
  one : Nat
  tSilu : Nat
  tSigmoid : Nat
  tSoftplus : Nat
  tExpneg : Nat
  /-- Sign flips of the two activation widths. -/
  signsD : Array Int
  signsI : Array Int

/-- The table index of a value in units of `1 / 64`: saturate, then shift to `[0, 2^b)`. -/
def lutIndex (c : Ctx) (a : Nat) : PB Nat := do
  let s ← sat a c.cfg.lutBits
  lin #[(1, s), (2 ^ (c.cfg.lutBits - 1), c.one)]

/-- A table applied to a value in units of `1 / 32` (the unit of projection outputs). -/
def act (c : Ctx) (t : Nat) (a : Nat) : PB Nat := do
  let a2 ← lin #[(2, a)]
  lut t (← lutIndex c a2)

def freshGains (n : Nat) : PB (Array Int) := do
  let mut out : Array Int := Array.mkEmpty n
  for _ in [0:n] do
    out := out.push (56 + (((← next) % 16 : Nat) : Int))
  pure out

/-- RMSNorm with gains in units of `1 / 64`, output in units of `1 / 32` saturated to 8 bits. -/
def normAct (xs : Regs) (gains : Array Int) : PB Regs := do
  let sq ← xs.mapM fun x => mul x x
  let ss ← lin (sq.map fun s => (1, s))
  let ms ← shr ss (log2 xs.size)
  let one ← const 1
  let ms1 ← lin #[(1, ms), (1, one)]
  let rms ← isqrt ms1
  let inv ← divf (← const (2 ^ 20)) rms
  let mut out : Regs := Array.mkEmpty xs.size
  for i in [0:xs.size] do
    let xg ← lin #[(gains.getD i 0, xs.getD i 0)]
    let y ← shr (← mul xg inv) 21
    out := out.push (← sat y 8)
  pure out

/-- A projection of 8-bit activations, rescaled to units of `1 / 32`. -/
def project (c : Ctx) (rows : Nat) (signs : Array Int) (xs : Regs) : PB Regs := do
  let m ← projMatrix c.cfg rows xs.size signs
  let ys ← matvec rows m xs
  let sh := 5 + (log2 (xs.size * c.cfg.hblock) + 1) / 2
  ys.mapM fun y => shr y sh

/-- Add a block's output to the residual stream and saturate to 16 bits. -/
def residual (xs ys : Regs) : PB Regs := do
  let mut out : Regs := Array.mkEmpty xs.size
  for i in [0:xs.size] do
    out := out.push (← sat (← add (xs.getD i 0) (ys.getD i 0)) 16)
  pure out

/-- SwiGLU: `down(silu(gate) ⊙ up)`. -/
def ffn (c : Ctx) (xs : Regs) : PB Regs := do
  let a ← normAct xs (← freshGains xs.size)
  let gu ← project c (2 * c.cfg.inter) c.signsD a
  let mut h : Regs := Array.mkEmpty c.cfg.inter
  for i in [0:c.cfg.inter] do
    let gs ← act c c.tSilu (gu.getD i 0)
    let uc ← sat (gu.getD (c.cfg.inter + i) 0) 8
    h := h.push (← sat (← shr (← mul gs uc) 6) 8)
  let y ← project c c.cfg.d c.signsI h
  residual xs y

/-- Unit-normalise a vector of table outputs: the result in units of `1 / 128`, 8 bits. -/
def unitNorm (xs : Regs) : PB Regs := do
  let sq ← xs.mapM fun x => mul x x
  let one ← const 1
  let ss ← lin (#[(1, one)] ++ sq.map fun s => (1, s))
  let n ← isqrt ss
  let inv ← divf (← const (2 ^ 16)) n
  xs.mapM fun x => do sat (← shr (← mul x inv) 9) 8

/-- One Gated DeltaNet layer. State: the last `convK - 1` projected inputs of the causal
convolution, and the matrix `S` of each head. -/
def gdnLayer (c : Ctx) (l : Nat) (xs : Regs) : PB Regs := do
  let cfg := c.cfg
  let hd := cfg.hd
  let kdim := cfg.heads * hd
  let qkvDim := 3 * kdim
  let a ← normAct xs (← freshGains xs.size)
  let pz ← project c (qkvDim + kdim) c.signsD a
  let qkv ← (slice pz 0 qkvDim).mapM fun r => sat r 12
  let z := slice pz qkvDim kdim
  -- Causal depthwise convolution over the last `convK` tokens, then SiLU.
  let tail ← stateInputs s!"gdn{l}.conv" ((cfg.convK - 1) * qkvDim) (-(2 ^ 11)) (2 ^ 11 - 1)
  let hist := tail ++ qkv
  stateOutput s!"gdn{l}.conv" (hist.extract qkvDim hist.size)
  let mut conv : Regs := Array.mkEmpty qkvDim
  for ch in [0:qkvDim] do
    let mut taps : Array (Int × Nat) := Array.mkEmpty cfg.convK
    for t in [0:cfg.convK] do
      let w : Int := (((← next) % 33 : Nat) : Int) - 16
      taps := taps.push (w, hist.getD (t * qkvDim + ch) 0)
    conv := conv.push (← act c c.tSilu (← shr (← lin taps) 5))
  let mut core : Regs := Array.mkEmpty kdim
  for h in [0:cfg.heads] do
    let qn ← unitNorm (slice conv (h * hd) hd)
    let kn ← unitNorm (slice conv (kdim + h * hd) hd)
    let v := slice conv (2 * kdim + h * hd) hd
    -- Gates: decay `α = exp(-A softplus(a))` and write strength `β = sigmoid(b)`, units `1 / 256`.
    let mut ga : Array (Int × Nat) := Array.mkEmpty a.size
    for x in a do
      ga := ga.push ((((← next) % 5 : Nat) : Int) - 2, x)
    let aRaw ← lin ga
    let mut gb : Array (Int × Nat) := Array.mkEmpty a.size
    for x in a do
      gb := gb.push ((((← next) % 5 : Nat) : Int) - 2, x)
    let bRaw ← lin gb
    let sp ← act c c.tSoftplus (← shr aRaw 3)
    let aConst : Int := 4 + (((← next) % 8 : Nat) : Int)
    let alpha ← lut c.tExpneg (← clamp (← shr (← lin #[(aConst, sp)]) 5) 0 cfg.lutBits)
    let beta ← act c c.tSigmoid (← shr bRaw 3)
    let sIn ← stateInputs s!"gdn{l}.S{h}" (hd * hd) (-(2 ^ 23)) (2 ^ 23)
    -- `e = v - ⌊α S k⌋`, `u = ⌊β e⌋`.
    let mut us : Regs := Array.mkEmpty hd
    for i in [0:hd] do
      let mut terms : Array (Int × Nat) := Array.mkEmpty hd
      for j in [0:hd] do
        terms := terms.push (1, ← mul (sIn.getD (i * hd + j) 0) (kn.getD j 0))
      let sk ← lin terms
      let pred ← shr (← mul alpha (← shr sk 7)) 8
      let e ← sat (← lin #[(64, v.getD i 0), (-1, pred)]) 16
      us := us.push (← shr (← mul beta e) 8)
    -- `S' = ⌊(α S + 2 u kᵀ) / 2^8⌋`.
    let mut sOut : Regs := Array.mkEmpty (hd * hd)
    for i in [0:hd] do
      for j in [0:hd] do
        let aS ← mul alpha (sIn.getD (i * hd + j) 0)
        let uk ← mul (us.getD i 0) (kn.getD j 0)
        sOut := sOut.push (← shr (← lin #[(1, aS), (2, uk)]) 8)
    stateOutput s!"gdn{l}.S{h}" sOut
    -- Readout `o = S' q`, then RMSNorm and the SiLU gate `z`.
    let mut o : Regs := Array.mkEmpty hd
    for i in [0:hd] do
      let mut terms : Array (Int × Nat) := Array.mkEmpty hd
      for j in [0:hd] do
        terms := terms.push (1, ← mul (sOut.getD (i * hd + j) 0) (qn.getD j 0))
      o := o.push (← sat (← shr (← lin terms) 13) 16)
    let on ← normAct o (← freshGains hd)
    for i in [0:hd] do
      let gate ← act c c.tSilu (z.getD (h * hd + i) 0)
      core := core.push (← sat (← shr (← mul (on.getD i 0) gate) 6) 8)
  let y ← project c cfg.d (c.signsD.extract 0 kdim) core
  residual xs y

/-- Rotation tables: `(cos, sin)` of `t π / 2^(i + 1)` in units of `1 / 127`, by integer
half-angle steps and a rotation per position. -/
def ropeTable (pairs ctx : Nat) : Array (Array (Int × Int)) :=
  let sc : Int := 2 ^ 30
  -- `cos` of `π / 2^(i + 1)`: `0` at `i = 0`, then `cos(x / 2) = √((1 + cos x) / 2)`.
  let cosOf := fun (i : Nat) => (List.range i).foldl (fun cs _ => (floorSqrt ((sc * (sc + cs) / 2).toNat) : Int)) 0
  Array.ofFn fun (t : Fin ctx) =>
    Array.ofFn fun (i : Fin pairs) =>
      let cs := cosOf i.val
      let sn : Int := floorSqrt (sc * sc - cs * cs).toNat
      let (cx, sx) := (List.range t.val).foldl (fun (p : Int × Int) _ => ((p.1 * cs - p.2 * sn) / sc, (p.2 * cs + p.1 * sn) / sc)) (sc, 0)
      ((127 * cx + sc / 2) / sc, (127 * sx + sc / 2) / sc)

/-- One attention layer. State: `ctx` key and value slots per key/value head. -/
def attnLayer (c : Ctx) (l : Nat) (xs pos mask : Regs) : PB Regs := do
  let cfg := c.cfg
  let ahd := cfg.ahd
  let qd := cfg.nh * ahd
  let kd := cfg.nkv * ahd
  let a ← normAct xs (← freshGains xs.size)
  let p ← project c (2 * qd + 2 * kd) c.signsD a
  let half := cfg.rot / 2
  let table := ropeTable half cfg.ctx
  -- `cos` and `sin` of each rotated pair at this position.
  let mut cs : Array (Nat × Nat) := Array.mkEmpty half
  for i in [0:half] do
    let entry := fun (t : Nat) => (table.getD t #[]).getD i (0, 0)
    let co ← lin (Array.ofFn fun (t : Fin cfg.ctx) => ((entry t.val).1, pos.getD t.val 0))
    let si ← lin (Array.ofFn fun (t : Fin cfg.ctx) => ((entry t.val).2, pos.getD t.val 0))
    cs := cs.push (co, si)
  -- Per-head RMSNorm, then the rotation of the first `rot` coordinates.
  let rotate := fun (ys : Regs) => do
    let n ← normAct ys (← freshGains ahd)
    let mut r1s : Regs := Array.mkEmpty half
    let mut r2s : Regs := Array.mkEmpty half
    for i in [0:half] do
      let (co, si) := cs.getD i (0, 0)
      let x1 := n.getD i 0
      let x2 := n.getD (i + half) 0
      r1s := r1s.push (← sat (← shr (← sub (← mul x1 co) (← mul x2 si)) 7) 8)
      r2s := r2s.push (← sat (← shr (← add (← mul x2 co) (← mul x1 si)) 7) 8)
    pure (r1s ++ r2s ++ n.extract cfg.rot n.size)
  let mut q : Array Regs := Array.mkEmpty cfg.nh
  for h in [0:cfg.nh] do
    q := q.push (← rotate (slice p (h * ahd) ahd))
  let mut k : Regs := Array.mkEmpty kd
  for h in [0:cfg.nkv] do
    k := k ++ (← rotate (slice p (2 * qd + h * ahd) ahd))
  let v ← (slice p (2 * qd + kd) kd).mapM fun r => sat r 8
  -- Write this position's key and value into their slot.
  let kIn ← stateInputs s!"attn{l}.K" (cfg.ctx * kd) (-128) 127
  let vIn ← stateInputs s!"attn{l}.V" (cfg.ctx * kd) (-128) 127
  let write := fun (old cur : Regs) => do
    let mut out : Regs := Array.mkEmpty (cfg.ctx * kd)
    for t in [0:cfg.ctx] do
      for j in [0:kd] do
        out := out.push (← sel (pos.getD t 0) (cur.getD j 0) (old.getD (t * kd + j) 0))
    pure out
  let kNew ← write kIn k
  let vNew ← write vIn v
  stateOutput s!"attn{l}.K" kNew
  stateOutput s!"attn{l}.V" vNew
  let neg ← const (-(2 ^ 22))
  let mut outs : Regs := Array.mkEmpty qd
  for h in [0:cfg.nh] do
    let g := h / (cfg.nh / cfg.nkv)
    let qh := q.getD h #[]
    -- Scores against every slot; unwritten slots get a score far below any real one.
    let mut scores : Regs := Array.mkEmpty cfg.ctx
    for t in [0:cfg.ctx] do
      let mut terms : Array (Int × Nat) := Array.mkEmpty ahd
      for j in [0:ahd] do
        terms := terms.push (1, ← mul (qh.getD j 0) (kNew.getD (t * kd + g * ahd + j) 0))
      scores := scores.push (← sel (mask.getD t 0) (← lin terms) neg)
    let mut mx := scores.getD 0 0
    for t in [1:cfg.ctx] do
      mx ← add mx (← clamp (← sub (scores.getD t 0) mx) 0 24)
    let es ← scores.mapM fun s => do
      lut c.tExpneg (← clamp (← shr (← sub mx s) 6) 0 cfg.lutBits)
    let z ← lin (#[(1, c.one)] ++ es.map fun e => (1, e))
    let inv ← divf (← const (2 ^ 16)) z
    let ps ← es.mapM fun e => do shr (← mul e inv) 8
    let mut out : Regs := Array.mkEmpty ahd
    for j in [0:ahd] do
      let mut terms : Array (Int × Nat) := Array.mkEmpty cfg.ctx
      for t in [0:cfg.ctx] do
        terms := terms.push (1, ← mul (ps.getD t 0) (vNew.getD (t * kd + g * ahd + j) 0))
      out := out.push (← shr (← lin terms) 8)
    -- The output gate of the layer: `out ⊙ sigmoid(gate)`.
    for j in [0:ahd] do
      let gt ← act c c.tSigmoid (p.getD (qd + h * ahd + j) 0)
      outs := outs.push (← sat (← shr (← mul (out.getD j 0) gt) 8) 8)
  let y ← project c cfg.d (c.signsD.extract 0 qd) outs
  residual xs y

/-- The sampling rule: the token of the logits `ls` under the public draw and inverse
temperature, and its one-hot vector. -/
def sample (c : Ctx) (ls : Regs) (draw invT : Nat) : PB (Nat × Regs) := do
  let mut mx := ls.getD 0 0
  for i in [1:ls.size] do
    mx ← add mx (← clamp (← sub (ls.getD i 0) mx) 0 24)
  let es ← ls.mapM fun s => do
    lut c.tExpneg (← clamp (← shr (← mul (← sub mx s) invT) 8) 0 c.cfg.lutBits)
  -- Cumulative weights.
  let mut cum : Regs := Array.mkEmpty es.size
  for i in [0:es.size] do
    cum := cum.push (← if i = 0 then pure (es.getD 0 0) else add (cum.getD (i - 1) 0) (es.getD i 0))
  let z := cum.getD (cum.size - 1) 0
  let d ← shr (← mul draw z) 32
  -- `ge_i = 1` when cumulative weight `i` is not above the draw. The token is their number, and
  -- entry `i` of its one-hot vector is `ge_{i-1} - ge_i` (`ge_{-1} = 1`).
  let ge ← cum.mapM fun ci => do clamp (← lin #[(1, d), (-1, ci), (1, c.one)]) 0 1
  let tok ← lin (ge.map fun g => (1, g))
  let mut hot : Regs := Array.mkEmpty ge.size
  for i in [0:ge.size] do
    let prev := if i = 0 then c.one else ge.getD (i - 1) 0
    hot := hot.push (← clamp (← sub prev (ge.getD i 0)) 0 1)
  pure (tok, hot)

def mkCtx (cfg : Cfg) : PB Ctx := do
  let one ← const 1
  let tabs := mkTables cfg.lutBits
  let tSilu ← table tabs.silu
  let tSigmoid ← table tabs.sigmoid
  let tSoftplus ← table tabs.softplus
  let tExpneg ← table tabs.expneg
  let signsD ← freshSigns cfg.d
  let signsI ← freshSigns cfg.inter
  pure { cfg, one, tSilu, tSigmoid, tSoftplus, tExpneg, signsD, signsI }

/-- The trunk of one token: embedding, every layer with its feed-forward block, the final norm
and the output projection. Returns the logits. -/
def trunk (c : Ctx) (tok pos mask : Regs) : PB Regs := do
  let cfg := c.cfg
  -- Embedding: one row per vocabulary entry, in units of `1 / 32`.
  let mut emb : Array Int := Array.mkEmpty (cfg.d * cfg.vocab)
  for _ in [0:cfg.d * cfg.vocab] do
    emb := emb.push ((((← next) % 129 : Nat) : Int) - 64)
  let mut xs ← matvec cfg.d emb tok
  let mut l := 0
  for isGdn in cfg.layers do
    xs ← if isGdn then gdnLayer c l xs else attnLayer c l xs pos mask
    xs ← ffn c xs
    l := l + 1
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
  let tok ← inputs "tok" cfg.vocab 0 1
  let pos ← inputs "pos" cfg.ctx 0 1
  let mask ← inputs "mask" cfg.ctx 0 1
  let draw ← inputs "draw" 1 0 (2 ^ 32 - 1)
  let invT ← inputs "invT" 1 0 1024
  let logits ← trunk c tok pos mask
  let (t, hot) ← sample c logits (draw.getD 0 0) (invT.getD 0 0)
  output "tok" #[t]
  output "hot" hot

def finish (st : PState) : Step :=
  let closed := st.stateIn.all fun (name, regs) =>
    match st.outs.find? (·.1 == name) with
    | some (_, outs) =>
      outs.size == regs.size && (Array.range regs.size).all fun i =>
        let bi := st.bnds.getD (regs.getD i 0) (0, 0)
        let bo := st.bnds.getD (outs.getD i 0) (0, 0)
        decide (bi.1 ≤ bo.1 ∧ bo.2 ≤ bi.2)
    | none => false
  { prog := { tables := st.tables, code := st.code, outs := st.outs.flatMap (·.2) }
    ins := st.ins.toList
    outs := st.outs.toList.map fun o => (o.1, o.2.size)
    closed
    err := st.err }

/-- **One token**: public inputs the one-hot token `tok`, the one-hot position `pos` and its
mask (`mask[t] = 1` for `t ≤` the position), the `draw`, `invT` and the state; outputs the next
state, the sampled token `tok`, and its one-hot vector `hot`, which is the `tok` input of the
next step of a session. -/
def stepProg (cfg : Cfg) (seed : UInt64) : Step := finish ((stepBuild cfg).run { rng := seed }).2

end Dsig.Infer
