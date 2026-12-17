import Dsig.Infer.Half

/-! # `Dsig.Infer.Reference`: one token of a ternary Bonsai model, every rounding stated

`step m T rope st tok` is the forward pass of one token through the layer stack of
`bonsai_model::BonsaiConfig` (Gated DeltaNet layers with a causal convolution and a recurrent
state, gated softmax attention layers with a key and value cache, SwiGLU feed-forward blocks,
RMSNorm before each, Hadamard-rotated ternary projections with `binary16` group scales, tied
embeddings): the reference computation a replay and a proof of the token share. It reads the
weights of the model file as they are (trits, `binary16` group scales, `binary32` vectors) and
computes every operation exactly on dyadic values; each stored result is rounded once, to
nearest with ties to even (`Dsig.Infer.Half`):

* **Activations** are `binary16` codes: the residual stream, every norm output, every
  projection output, every table input and output, the key and value cache, the convolution
  history.
* **A projection** `y = W (H (s ⊙ x)) / √B` is exact: the input's `binary16` values are integers
  at `2^-24`, the sign flips and the blockwise Walsh-Hadamard transform `H` are integer sums,
  each row is `Σ_b scale_b Σ_{i ∈ b} t_i x_i` over trits `t_i` and group scales, and the
  output is rounded once to `binary16` after the factor `1 / √B` (`invSqrt`: a power of two,
  times `⌊2^61.5⌋ / 2^61` when `log2 B` is odd). The logits are rounded to integers at `2^-16`.
* **RMSNorm** (`rms`) sums the squares exactly, adds the model's `ε` (its `binary64` value,
  exactly), takes `R = ⌊2^40 / √(mean + ε)⌋` by an integer square root, and rounds each output
  `x_i w_i R` once. The delta-net's gated norm multiplies by `silu z_i` before that rounding.
* **Tables** (`Half.Tables`) give SiLU, the sigmoid, softplus and `exp` from a `binary16` code;
  their inputs are rounded to `binary16` from the exact value they read.
* **Gated DeltaNet**: the convolution sums `binary32` taps times `binary16` inputs exactly and
  rounds before SiLU. `q` and `k` are L2-normalised with the same square root and rounded to
  integers at `2^-15` (`q̂`, `k̂`). `β = sigmoid b`, `α = exp (A · softplus (a + dt))` at
  `2^-24` (`Tables.expQ24`). The state `S` is integers at `2^-24`, saturated at `|S| ≤ 2^14`.
  One step is the delta rule with one rounding per state entry: `w = Sᵀ k̂` exact,
  `δ = rne(β (v - α w))` at `2^-24` saturated at `|δ| ≤ 2^22`, `S ← sat(rne(α S + k̂ δᵀ))`,
  and the readout `o = Sᵀ q̂ / √d` rounded to `binary16` (`gdnHead`). With these bounds every
  product and sum of the state update fits a signed 64-bit integer, which is how it runs.
* **Attention**: `q` and `k` are RMS-normalised per head, then rotated by `cos` and `sin` of
  `pos θ^(-2i/r)` held at `2^-30` (`Half.HP`), and rounded. A score `q·k` is exact; `score -
  max` scaled by `1 / √d` is rounded to `binary16` and read through `exp`; the head's output
  `Σ_t e_t v_t sigmoid(g) / Σ_t e_t` is one exact division, rounded.
* Residual adds and the SwiGLU product `silu(g) u` are exact sums and products, rounded.

The computation of one token is a pure function of the model, the state and the token: the
tasks that split the projections' rows and the heads compute the same values a sequential map
would (`Task.get (Task.spawn f) = f ()`).
-/
namespace Dsig.Infer.Reference

set_option autoImplicit false

open Dsig.Infer.Half

/-! ## The model -/

structure Config where
  layers : Nat
  d : Nat
  inter : Nat
  vocab : Nat
  /-- Gated DeltaNet key heads, value heads, head width and convolution length. -/
  nk : Nat
  nv : Nat
  hd : Nat
  convK : Nat
  /-- Attention query heads, key/value heads, head width and rotated width. -/
  nh : Nat
  nkv : Nat
  ahd : Nat
  rotDim : Nat
  /-- Hadamard block. -/
  block : Nat
  /-- `ε = epsM / 2^epsE`. -/
  epsM : Nat
  epsE : Nat
  /-- Rotary base. -/
  theta : Nat
  /-- `0`: projection inputs are read exactly. `b > 0`: each projection input vector is first
  rounded to a block scale, `b`-bit signed integers times one power of two (`blockRound`). -/
  inBits : Nat := 0
  deriving Repr

def Config.kdim (c : Config) : Nat := c.nk * c.hd
def Config.vdim (c : Config) : Nat := c.nv * c.hd
def Config.qkvDim (c : Config) : Nat := 2 * c.kdim + c.vdim

/-- A ternary projection: `n` rows of `k` trits (stored as `t + 1`, one per byte) with one
`binary16` scale per 128 trits (`scales`, at `2^-24`), its input flipped by `negate` and
transformed by the blockwise Hadamard transform when `rotated`. -/
structure Proj where
  n : Nat
  k : Nat
  trits : ByteArray
  scales : Array Int
  rotated : Bool
  negate : Array Bool
  deriving Inhabited

inductive Mixer where
  | gdn (inProj : Proj) (conv ssmA dtBias alpha beta ssmNorm : F32) (ssmOut : Proj)
  | attn (inProj : Proj) (qNorm kNorm : F32) (out : Proj)
  deriving Inhabited

structure Layer where
  attnNorm : F32
  mixer : Mixer
  postNorm : F32
  gateUp : Proj
  down : Proj
  deriving Inhabited

/-- `embed` holds the embedding rows; `embed.rotated` means each row is read through the
inverse rotation (`H` then the sign flips, divided by `√B`). -/
structure Model where
  cfg : Config
  layers : Array Layer
  outNorm : F32
  lmHead : Proj
  embed : Proj

/-! ## Fixed-point helpers -/

/-- `⌊2^61.5⌋`. -/
def sqrtHalfC : Nat := Nat.sqrt (2 ^ 123)

/-- `1 / √n` for a power of two `n`, as `(c, s)` with `1 / √n ≈ c / 2^s`. Exact when `log2 n` is
even. -/
def invSqrt (n : Nat) : Nat × Nat :=
  let b := Nat.log2 n
  if b % 2 = 0 then (1, b / 2) else (sqrtHalfC, 61 + (b + 1) / 2)

/-- A code's value times `2^24`, as a `Float` (exact: below `2^40`). -/
@[inline] def q24F (c : UInt16) : Float :=
  let m := (c &&& 0x3FF).toUInt64
  let e := ((c >>> 10) &&& 0x1F).toUInt64
  let v := if e == 0 then m else (1024 + m) <<< (e - 1)
  if c &&& 0x8000 != 0 then -(v.toFloat) else v.toFloat

/-- A code's value times `2^24`, as an `Int64`. -/
@[inline] def q24L (c : UInt16) : Int64 :=
  let m := (c &&& 0x3FF).toUInt64
  let e := ((c >>> 10) &&& 0x1F).toUInt64
  let v := (if e == 0 then m else (1024 + m) <<< (e - 1)).toInt64
  if c &&& 0x8000 != 0 then -v else v

/-- `v / 2^s + off` rounded to nearest, ties to even (`1 ≤ s ≤ 62`; `v` and the result fit 63
bits): floor quotient and remainder, the tie decided on the parity of the result. -/
@[inline] def rneOff64 (v : Int64) (s : Int64) (off : Int64) : Int64 :=
  let q := (v >>> s) + off
  let r := v - ((v >>> s) <<< s)
  let h := (1 : Int64) <<< (s - 1)
  if r > h || (r == h && (q &&& 1) == 1) then q + 1 else q

/-- `v / 2^s` rounded to nearest, ties to even. -/
@[inline] def rne64 (v : Int64) (s : Int64) : Int64 := rneOff64 v s 0

@[inline] def sat64 (v lim : Int64) : Int64 := if v > lim then lim else if v < -lim then -lim else v

/-- Apply `f` to `0, …, n-1` in tasks of contiguous rows. -/
def parMap {α : Type} (n : Nat) (f : Nat → α) : Array α :=
  let build (lo hi : Nat) : Array α := Id.run do
    let mut out := Array.mkEmpty (hi - lo)
    for i in [lo:hi] do
      out := out.push (f i)
    return out
  if n < 512 then build 0 n else
  let c := 96
  let sz := (n + c - 1) / c
  let tasks := (List.range c).map fun i =>
    Task.spawn fun _ => build (min n (i * sz)) (min n ((i + 1) * sz))
  tasks.foldl (fun acc t => acc ++ t.get) (Array.mkEmpty n)

/-! ## Projections -/

/-- A vector's values at `2^-24`; with `bits > 0`, rounded to a block scale: with `L` the bit
length of the largest magnitude and `s = max 0 (L + 1 - bits)`, each value becomes
`rne(x / 2^s) 2^s`, so the vector is `bits`-bit signed integers times `2^(s - 24)`. -/
def blockRound (bits : Nat) (x : Array UInt16) : Array Int :=
  let xi := x.map toQ24
  if bits = 0 then xi else
  let L := (xi.foldl (fun (m : Nat) (v : Int) => max m v.natAbs) 0).log2 + 1
  let s := L + 1 - bits
  if s = 0 then xi else xi.map fun v => rneShrInt v s * 2 ^ s

/-- The blockwise Walsh-Hadamard transform, unnormalised, in place. -/
def fwht (block : Nat) (v : FloatArray) : FloatArray := Id.run do
  let mut v := v
  for b in [0:v.size / block] do
    let base := b * block
    for st in [0:Nat.log2 block] do
      let h := 2 ^ st
      for s in [0:block / (2 * h)] do
        for i in [0:h] do
          let p := base + s * 2 * h + i
          let a := v.get! p
          let c := v.get! (p + h)
          v := v.set! p (a + c)
          v := v.set! (p + h) (a - c)
  return v

/-- The input of `p` at `2^-24`, flipped and Hadamard-transformed (unnormalised) when
`p.rotated`. Every value stays below `2^49`, exact in a `Float`. -/
def Proj.input (p : Proj) (block : Nat) (x : Array UInt16) (inBits : Nat := 0) : FloatArray := Id.run do
  let xs := blockRound inBits x
  let mut v := FloatArray.emptyWithCapacity p.k
  for i in [0:p.k] do
    let f := Float.ofInt xs[i]!
    v := v.push (if p.rotated && p.negate[i]! then -f else f)
  return if p.rotated then fwht block v else v

/-- `x = h 2^26 + l` with `0 ≤ l < 2^26`, for every entry of an input (exact in `Float`s). -/
def split26 (xs : FloatArray) : FloatArray × FloatArray := Id.run do
  let mut hs := FloatArray.emptyWithCapacity xs.size
  let mut ls := FloatArray.emptyWithCapacity xs.size
  for i in [0:xs.size] do
    let x := xs.get! i
    let h := (x / 67108864.0).floor
    hs := hs.push h
    ls := ls.push (x - h * 67108864.0)
  return (hs, ls)

/-- `Σ_{i < 128} t_i x_{xb+i}` over the trits at `tb`, with `x = h 2^26 + l` split by
`split26`: each half's sum stays below `2^34`, exact in a `Float`. -/
def dot128 (tr : ByteArray) (xh xl : FloatArray) (tb xb i : Nat) (ah al : Float) : Int64 :=
  if i < 128 then
    let t := (tr.get! (tb + i)).toUInt64.toFloat - 1.0
    dot128 tr xh xl tb xb (i + 1) (ah + t * xh.get! (xb + i)) (al + t * xl.get! (xb + i))
  else ah.toInt64 * 67108864 + al.toInt64
termination_by 128 - i

/-- Row `j` of `p` on a split input from `Proj.input`: the exact sum at `2^-48`. -/
def Proj.rowZ (p : Proj) (x : FloatArray × FloatArray) (j : Nat) : Int := Id.run do
  let kb := p.k / 128
  let mut z : Int := 0
  for b in [0:kb] do
    let t := dot128 p.trits x.1 x.2 ((j * kb + b) * 128) (b * 128) 0 0 0
    z := z + t.toInt * p.scales[j * kb + b]!
  return z

/-- A projection with `binary16` outputs. -/
def Proj.apply (p : Proj) (block : Nat) (x : Array UInt16) (inBits : Nat := 0) : Array UInt16 :=
  let xs := split26 (p.input block x inBits)
  let (c, s) := if p.rotated then invSqrt block else (1, 0)
  parMap p.n fun j => ofScaled (p.rowZ xs j * c) (48 + s)

/-- A projection with outputs rounded to integers at `2^-16` (the logits). -/
def Proj.applyQ16 (p : Proj) (block : Nat) (x : Array UInt16) (inBits : Nat := 0) : Array Int :=
  let xs := split26 (p.input block x inBits)
  let (c, s) := if p.rotated then invSqrt block else (1, 0)
  parMap p.n fun j => rneShrInt (p.rowZ xs j * c) (48 + s - 16)

/-- Embedding row `tok`: trits times group scales, through the inverse rotation when
`e.rotated`, rounded to `binary16`. -/
def embedRow (e : Proj) (block : Nat) (tok : Nat) : Array UInt16 := Id.run do
  let kb := e.k / 128
  let mut v := FloatArray.emptyWithCapacity e.k
  for i in [0:e.k] do
    let t := e.trits.get! (tok * e.k + i)
    let sc := e.scales[tok * kb + i / 128]!
    v := v.push (if t == 2 then Float.ofInt sc else if t == 0 then Float.ofInt (-sc) else 0)
  if !e.rotated then return (Array.range e.k).map fun i => ofScaled (v.get! i).toInt64.toInt 24
  let w := fwht block v
  let (c, s) := invSqrt block
  return (Array.range e.k).map fun i =>
    let z := (w.get! i).toInt64.toInt
    ofScaled ((if e.negate[i]! then -z else z) * c) (24 + s)

/-! ## Norms -/

/-- `R = ⌊2^40 / √(ss / 2^48 / n + ε)⌋` for a sum of squares `ss` at `2^-48`. -/
def rsqrtQ40 (c : Config) (ss : Nat) (n : Nat) : Nat :=
  let (num, den) :=
    if c.epsE ≥ 48 then (ss * 2 ^ (c.epsE - 48) + n * c.epsM, n * 2 ^ c.epsE)
    else (ss + n * c.epsM * 2 ^ (48 - c.epsE), n * 2 ^ 48)
  Nat.sqrt (den * 2 ^ 80 / num)

/-- RMSNorm of each `dim`-wide row of `x` with weights `w`, times `extra[i]` (at `2^-24`) when
given, rounded to `binary16`. -/
def rms (c : Config) (x : Array UInt16) (dim : Nat) (w : F32) (extra : Option (Array Int) := none) :
    Array UInt16 := Id.run do
  let xi := x.map toQ24
  let mut out := Array.mkEmpty x.size
  for r in [0:x.size / dim] do
    let mut ss : Nat := 0
    for i in [0:dim] do
      ss := ss + (xi[r * dim + i]!.natAbs) ^ 2
    let R := rsqrtQ40 c ss dim
    for i in [0:dim] do
      let v := xi[r * dim + i]! * w.w[i]! * R
      out := out.push <| match extra with
        | none => ofScaled v (24 + w.scale + 40)
        | some e => ofScaled (v * e[r * dim + i]!) (24 + w.scale + 40 + 24)
  return out

/-- L2 normalisation of each `dim`-wide row to integers at `2^-15`, as a `Float` (exact). -/
def unitQ15 (c : Config) (x : Array UInt16) (dim : Nat) : FloatArray := Id.run do
  let xi := x.map toQ24
  let mut out := FloatArray.emptyWithCapacity x.size
  for r in [0:x.size / dim] do
    let mut ss : Nat := 0
    for i in [0:dim] do
      ss := ss + (xi[r * dim + i]!.natAbs) ^ 2
    let R := rsqrtQ40 c ss 1
    for i in [0:dim] do
      out := out.push (Float.ofInt (rneShrInt (xi[r * dim + i]! * R) 49))
  return out

/-! ## Gated DeltaNet -/

/-- The recurrent state of one value head: `hd × hd` integers at `2^-24`, `S[i][j]` at
`i * hd + j`, held exactly in `Float`s (`|S| ≤ 2^38`). -/
abbrev HeadState := FloatArray

def sLim : Int64 := 2 ^ 38
def dLim : Int := 2 ^ 46

/-- One head's update and readout. `k`, `q` at `2^-15`, `v` at `2^-24`, `α` and `β` at `2^-24`,
the state at `2^-24`. With `w = Sᵀ k` exact, `δ = sat(rne(β (v - α w)))` at `2^-24` and the new
state `S' = sat(rne(α S + k δᵀ))`, one rounding per entry; the readout is `o = S'ᵀ q` at
`2^-39`, exact. `α S` and `k δ` fit 62 bits; the rounding of their sum at `2^-48` is taken on `α S + (k δ mod 2^15) 2^9` with the integer
`⌊k δ / 2^15⌋` added before the tie is decided (`rneOff64`), which is the same integer. -/
def gdnHead (hd : Nat) (S : HeadState) (k q : FloatArray) (kb qb : Nat) (v : Array Int64)
    (vb : Nat) (α : Int64) (β : Int) : HeadState × Array Int64 := Id.run do
  let mut δ : Array Int64 := Array.mkEmpty hd
  for j in [0:hd] do
    let mut w : Int64 := 0
    for i in [0:hd] do
      w := w + (S.get! (i * hd + j)).toInt64 * (k.get! (kb + i)).toInt64
    let e := (v[vb + j]!.toInt * 2 ^ 39 - α.toInt * w.toInt) * β
    let d := rneShrInt e 63
    δ := δ.push (Int64.ofInt (if d > dLim then dLim else if d < -dLim then -dLim else d))
  let mut S := S
  let mut o : Array Int64 := Array.mkEmpty hd
  for j in [0:hd] do
    let mut acc : Int64 := 0
    let dj := δ[j]!
    for i in [0:hd] do
      let b := (k.get! (kb + i)).toInt64 * dj
      let bh := b >>> 15
      let s := sat64 (rneOff64 ((S.get! (i * hd + j)).toInt64 * α + ((b - (bh <<< 15)) <<< 9)) 24 bh) sLim
      S := S.set! (i * hd + j) s.toFloat
      acc := acc + s * (q.get! (qb + i)).toInt64
    o := o.push acc
  return (S, o)

structure GdnState where
  /-- The last `convK - 1` convolution inputs, oldest first. -/
  tail : Array UInt16
  heads : Array HeadState
  deriving Inhabited

/-- The key and value cache, each value at `2^-24` held exactly in a `Float`. -/
structure AttnState where
  keys : FloatArray
  vals : FloatArray
  deriving Inhabited

inductive LayerState where
  | gdn (s : GdnState)
  | attn (s : AttnState)
  deriving Inhabited

structure State where
  pos : Nat
  layers : Array LayerState

def State.init (m : Model) : State :=
  let c := m.cfg
  { pos := 0
    layers := m.layers.map fun l => match l.mixer with
      | .gdn .. => .gdn { tail := Array.replicate ((c.convK - 1) * c.qkvDim) 0
                          heads := Array.replicate c.nv (FloatArray.mk (Array.replicate (c.hd * c.hd) 0)) }
      | .attn .. => .attn { keys := .empty, vals := .empty } }

/-- `Σ_i w[row * x.size + i] x_i` at `2^-(w.scale + 24)`. -/
def denseRow (w : F32) (xi : Array Int) (row : Nat) : Int := Id.run do
  let mut acc : Int := 0
  for i in [0:xi.size] do
    acc := acc + w.w[row * xi.size + i]! * xi[i]!
  return acc

/-- The delta-net mixer of one layer on the normed input `xn`. -/
def gdnMix (c : Config) (T : Tables) (inProj : Proj) (conv ssmA dtBias alpha beta ssmNorm : F32)
    (ssmOut : Proj) (st : GdnState) (xn : Array UInt16) : GdnState × Array UInt16 := Id.run do
  let y := inProj.apply c.block xn c.inBits
  let qkv := y.extract 0 c.qkvDim
  let z := y.extract c.qkvDim (c.qkvDim + c.vdim)
  let xi := xn.map toQ24
  -- Decay and write strength per value head.
  let mut αs : Array Int64 := Array.mkEmpty c.nv
  let mut βs : Array Int := Array.mkEmpty c.nv
  for h in [0:c.nv] do
    let sh := max (alpha.scale + 24) dtBias.scale
    let a := denseRow alpha xi h * 2 ^ (sh - alpha.scale - 24) + dtBias.w[h]! * 2 ^ (sh - dtBias.scale)
    let sp := T.softplus[(ofScaled a sh).toNat]!
    let g := ofScaled (ssmA.w[h]! * toQ24 sp) (ssmA.scale + 24)
    αs := αs.push (Int64.ofInt T.expQ24[g.toNat]!)
    let b := ofScaled (denseRow beta xi h) (beta.scale + 24)
    βs := βs.push (toQ24 T.sigmoid[b.toNat]!)
  -- Causal convolution over the last `convK` inputs, then SiLU.
  let hist := st.tail ++ qkv
  let mut act : Array UInt16 := Array.mkEmpty c.qkvDim
  for ch in [0:c.qkvDim] do
    let mut acc : Int := 0
    for j in [0:c.convK] do
      acc := acc + conv.w[ch * c.convK + j]! * toQ24 hist[j * c.qkvDim + ch]!
    act := act.push T.silu[(ofScaled acc (conv.scale + 24)).toNat]!
  let tail := hist.extract c.qkvDim hist.size
  let q := unitQ15 c (act.extract 0 c.kdim) c.hd
  let k := unitQ15 c (act.extract c.kdim (2 * c.kdim)) c.hd
  let v := (act.extract (2 * c.kdim) c.qkvDim).map q24L
  -- One task per value head; value head `h` reads key head `h % nk`.
  let tasks := (List.range c.nv).map fun h =>
    Task.spawn fun _ =>
      let kh := h % c.nk
      gdnHead c.hd st.heads[h]! k q (kh * c.hd) (kh * c.hd) v (h * c.hd) αs[h]! βs[h]!
  let res := tasks.toArray.map Task.get
  let (oc, os) := invSqrt c.hd
  let core : Array UInt16 := res.foldl (fun acc (_, o) =>
    acc ++ o.map fun x => ofScaled (x.toInt * oc) (39 + os)) (Array.mkEmpty c.vdim)
  -- Gated RMSNorm per head, `silu z` folded into the rounding.
  let sz := z.map fun x => toQ24 T.silu[x.toNat]!
  let gated := rms c core c.hd ssmNorm (some sz)
  return ({ tail, heads := res.map (·.1) }, ssmOut.apply c.block gated c.inBits)

/-! ## Attention -/

/-- The rotary frequencies `θ^(-2i/r)` at scale `2^128`. -/
def ropeFreqs (c : Config) : Array Nat :=
  let lt := HP.log c.theta 0
  (Array.range (c.rotDim / 2)).map fun (i : Nat) =>
    let (E, k) := HP.exp ((-(2 * (i : Int)) * lt) / (c.rotDim : Int))
    if k ≥ 0 then E.toNat <<< k.toNat else E.toNat >>> (-k).toNat

/-- `cos` and `sin` of each rotary angle at `pos`, as integers at `2^-30`. -/
def ropeAt (freqs : Array Nat) (pos : Nat) : Array (Int × Int) :=
  freqs.map fun f =>
    let (cs, sn) := HP.cosSin ((pos * f : Nat) : Int)
    (rneShrInt cs 98, rneShrInt sn 98)

/-- Rotate the first `rotDim` entries of each `dim`-wide head of `x` (pairs `i`, `i + rotDim/2`). -/
def rope (c : Config) (cs : Array (Int × Int)) (x : Array UInt16) (dim : Nat) : Array UInt16 := Id.run do
  let half := c.rotDim / 2
  let mut out := x
  for h in [0:x.size / dim] do
    for i in [0:half] do
      let (co, si) := cs[i]!
      let a := toQ24 x[h * dim + i]!
      let b := toQ24 x[h * dim + i + half]!
      out := out.set! (h * dim + i) (ofScaled (a * co - b * si) 54)
      out := out.set! (h * dim + i + half) (ofScaled (b * co + a * si) 54)
  return out

/-- `x = h 2^20 + l` with `0 ≤ l < 2^20` (an integer below `2^40` held in a `Float`). -/
@[inline] def split20 (x : Float) : Float × Float :=
  let h := (x / 1048576.0).floor
  (h, x - h * 1048576.0)

/-- `Σ_{d < n} q_{qb+d} k_{kb+d}` exactly, for integers below `2^40` held in `Float`s: the
three partial sums of the `2^20` halves each stay below `2^50`. -/
def dotQ24 (q k : FloatArray) (qb kb n : Nat) : Int := Id.run do
  let mut hh : Float := 0
  let mut hl : Float := 0
  let mut ll : Float := 0
  for d in [0:n] do
    let (qh, ql) := split20 (q.get! (qb + d))
    let (kh, kl) := split20 (k.get! (kb + d))
    hh := hh + qh * kh
    hl := hl + (qh * kl + ql * kh)
    ll := ll + ql * kl
  return hh.toInt64.toInt * 2 ^ 40 + hl.toInt64.toInt * 2 ^ 20 + ll.toInt64.toInt

/-- One query head over the cache: `Σ_t e_t v_t sigmoid(g) / Σ_t e_t`. The cache holds values
at `2^-24`; `e_t ≤ 2^24`, so `Σ_t e_t v_t` is summed exactly in two 64-bit halves for up to
`2^18` positions. -/
def attnHead (c : Config) (T : Tables) (q : FloatArray) (qb : Nat) (keys vals : FloatArray)
    (kvh len : Nat) (gate : Array UInt16) (gb : Nat) : Array UInt16 := Id.run do
  let ahd := c.ahd
  let stride := c.nkv * ahd
  let mut sc : Array Int := Array.mkEmpty len
  for t in [0:len] do
    sc := sc.push (dotQ24 q keys qb (t * stride + kvh * ahd) ahd)
  let mx := sc.foldl max (sc[0]!)
  let (ac, as) := invSqrt ahd
  let es : Array Int64 := sc.map fun s =>
    Int64.ofInt (toQ24 T.exp[(ofScaled ((s - mx) * ac) (48 + as)).toNat]!)
  let den := (es.foldl (fun (a : Int) (e : Int64) => a + e.toInt) 0).toNat
  return (Array.range ahd).map fun d => Id.run do
    let mut ah : Int64 := 0
    let mut al : Int64 := 0
    for t in [0:len] do
      let (vh, vl) := split20 (vals.get! (t * stride + kvh * ahd + d))
      ah := ah + es[t]! * vh.toInt64
      al := al + es[t]! * vl.toInt64
    let acc := ah.toInt * 2 ^ 20 + al.toInt
    ofRatio (acc * toQ24 T.sigmoid[gate[gb + d]!.toNat]!) den 48

def attnMix (c : Config) (T : Tables) (cs : Array (Int × Int)) (inProj : Proj) (qNorm kNorm : F32)
    (out : Proj) (st : AttnState) (xn : Array UInt16) : AttnState × Array UInt16 :=
  let y := inProj.apply c.block xn c.inBits
  let qd := c.nh * c.ahd
  let kd := c.nkv * c.ahd
  let qRaw := (Array.range qd).map fun i => y[(i / c.ahd) * 2 * c.ahd + i % c.ahd]!
  let gate := (Array.range qd).map fun i => y[(i / c.ahd) * 2 * c.ahd + c.ahd + i % c.ahd]!
  let kRaw := y.extract (2 * qd) (2 * qd + kd)
  let v := y.extract (2 * qd + kd) (2 * qd + 2 * kd)
  let q := rope c cs (rms c qRaw c.ahd qNorm) c.ahd
  let k := rope c cs (rms c kRaw c.ahd kNorm) c.ahd
  let st := { keys := k.foldl (fun a x => a.push (q24F x)) st.keys
              vals := v.foldl (fun a x => a.push (q24F x)) st.vals : AttnState }
  let len := st.keys.size / kd
  let qf := FloatArray.mk (q.map q24F)
  let gqa := c.nh / c.nkv
  let tasks := (List.range c.nh).map fun h =>
    Task.spawn fun _ => attnHead c T qf (h * c.ahd) st.keys st.vals (h / gqa) len gate (h * c.ahd)
  let o := tasks.foldl (fun acc t => acc ++ t.get) (Array.mkEmpty qd)
  (st, out.apply c.block o c.inBits)

/-! ## One token -/

/-- `a + b`, rounded. -/
def addH (a b : Array UInt16) : Array UInt16 :=
  (Array.range a.size).map fun i => ofScaled (toQ24 a[i]! + toQ24 b[i]!) 24

/-- The SwiGLU block on the residual `h`, and the residual after it. -/
def ffn (c : Config) (T : Tables) (l : Layer) (h : Array UInt16) : Array UInt16 :=
  let xn := rms c h c.d l.postNorm
  let gu := l.gateUp.apply c.block xn c.inBits
  let act := (Array.range c.inter).map fun i =>
    ofScaled (toQ24 T.silu[gu[i]!.toNat]! * toQ24 gu[c.inter + i]!) 48
  addH h (l.down.apply c.block act c.inBits)

/-- One token: the state after it and the logits at `2^-16`. -/
def step (m : Model) (T : Tables) (freqs : Array Nat) (st : State) (tok : Nat) :
    State × Array Int := Id.run do
  let c := m.cfg
  let cs := ropeAt freqs st.pos
  let mut x := embedRow m.embed c.block tok
  let mut layers := st.layers
  for li in [0:m.layers.size] do
    let l := m.layers[li]!
    let xn := rms c x c.d l.attnNorm
    let ls := layers[li]!
    layers := layers.set! li default
    match l.mixer, ls with
    | .gdn inProj conv ssmA dtBias alpha beta ssmNorm ssmOut, .gdn s =>
      let (s', o) := gdnMix c T inProj conv ssmA dtBias alpha beta ssmNorm ssmOut s xn
      layers := layers.set! li (.gdn s')
      x := ffn c T l (addH x o)
    | .attn inProj qNorm kNorm out, .attn s =>
      let (s', o) := attnMix c T cs inProj qNorm kNorm out s xn
      layers := layers.set! li (.attn s')
      x := ffn c T l (addH x o)
    | _, _ => pure ()
  let logits := m.lmHead.applyQ16 c.block (rms c x c.d m.outNorm) c.inBits
  return ({ pos := st.pos + 1, layers }, logits)

/-! ## Census

What one `step` computes, counted from the configuration and the layer kinds: the input of a
proof's pricing. `macs` are trit products of the projections; `dense` the `binary32` products
(the delta-net's `a`/`b` rows and the convolution); `tables` the reads of each table; `round16`
the results rounded to `binary16` (each one remainder a proof range-checks), `roundFix` the other
integer roundings (`q̂`, `k̂`, `δ`, the state entries, the logits); `state` the delta-net state
entries rewritten; `exact` the other exact products of two values (state products, scores, the
weighted values, the norms' and gates' products); `sqrts` the integer square roots. -/

structure Census where
  macs : Nat := 0
  dense : Nat := 0
  silu : Nat := 0
  sigmoid : Nat := 0
  softplus : Nat := 0
  exp : Nat := 0
  expQ24 : Nat := 0
  round16 : Nat := 0
  roundFix : Nat := 0
  state : Nat := 0
  exact : Nat := 0
  sqrts : Nat := 0
  deriving Repr

def Census.add (a b : Census) : Census :=
  { macs := a.macs + b.macs, dense := a.dense + b.dense, silu := a.silu + b.silu
    sigmoid := a.sigmoid + b.sigmoid, softplus := a.softplus + b.softplus, exp := a.exp + b.exp
    expQ24 := a.expQ24 + b.expQ24, round16 := a.round16 + b.round16
    roundFix := a.roundFix + b.roundFix, state := a.state + b.state, exact := a.exact + b.exact
    sqrts := a.sqrts + b.sqrts }

/-- RMSNorm of `n` values in rows of `dim`, and a projection `k → n`. -/
def Census.norm (n dim : Nat) : Census := { round16 := n, exact := n, sqrts := n / dim }
def Census.proj (k n : Nat) : Census := { macs := k * n, round16 := n }

/-- The SwiGLU block and its two residual adds. -/
def Census.ffn (c : Config) : Census :=
  (Census.norm c.d c.d).add <| (Census.proj c.d (2 * c.inter)).add <|
    (({ silu := c.inter, round16 := c.inter, exact := c.inter } : Census).add <|
      (Census.proj c.inter c.d).add { round16 := 2 * c.d })

def Census.gdn (c : Config) : Census :=
  let hd2 := c.hd * c.hd
  (Census.norm c.d c.d).add <| (Census.proj c.d (c.qkvDim + c.vdim)).add <|
  ({ dense := 2 * c.nv * c.d + c.qkvDim * c.convK, softplus := c.nv, expQ24 := c.nv,
     sigmoid := c.nv, silu := c.qkvDim + c.vdim, round16 := 3 * c.nv + c.qkvDim + 2 * c.vdim,
     roundFix := 2 * c.kdim + c.vdim + c.nv * hd2, state := c.nv * hd2,
     exact := 2 * c.kdim + c.nv * (4 * hd2 + c.hd) + 2 * c.vdim, sqrts := 2 * c.nk + c.nv } : Census).add <|
  (Census.proj c.vdim c.d).add (Census.ffn c)

/-- An attention layer when the cache holds `len` positions after the write. -/
def Census.attn (c : Config) (len : Nat) : Census :=
  let qd := c.nh * c.ahd
  let kd := c.nkv * c.ahd
  let pairs := (c.nh + c.nkv) * (c.rotDim / 2)
  (Census.norm c.d c.d).add <| (Census.proj c.d (2 * qd + 2 * kd)).add <|
  (Census.norm qd c.ahd).add <| (Census.norm kd c.ahd).add <|
  ({ round16 := 2 * pairs + c.nh * len + qd, exact := 4 * pairs + 2 * c.nh * len * c.ahd + qd,
     exp := c.nh * len, sigmoid := qd } : Census).add <|
  (Census.proj qd c.d).add (Census.ffn c)

/-- One token at position `pos` (the cache then holds `pos + 1` positions). -/
def Model.census (m : Model) (pos : Nat) : Census :=
  let c := m.cfg
  let body := m.layers.foldl (fun acc l => acc.add <| match l.mixer with
    | .gdn .. => Census.gdn c
    | .attn .. => Census.attn c (pos + 1)) ({ round16 := c.d } : Census)
  body.add <| (Census.norm c.d c.d).add { macs := c.d * c.vocab, roundFix := c.vocab }

/-! ## Checks -/

-- The 64-bit rounding agrees with `Half.rneShrInt` on a sweep of both signs, and on ties.
#guard (List.range 4000).all fun i =>
  let v : Int := (i : Int) * 1237 - 2470000
  let off : Int := ((i % 7 : Nat) : Int) - 3
  (rneOff64 (Int64.ofInt v) 10 (Int64.ofInt off)).toInt = rneShrInt (v + off * 1024) 10
#guard (List.range 64).all fun i =>
  let off : Int := ((i % 3 : Nat) : Int)
  (rneOff64 (Int64.ofInt (((i : Int) - 32) * 512)) 10 (Int64.ofInt off)).toInt =
    rneShrInt (((i : Int) - 32) * 512 + off * 1024) 10

-- The split sums are the exact integer sums, at the bounds they are stated for.
#guard
  let xs := (List.range 256).map fun i : Nat => ((i * 2654435761 % 2 ^ 40 : Nat) : Int) - (if i % 3 = 0 then 2 ^ 40 - 1 else 0)
  let ys := (List.range 256).map fun i : Nat => ((i * 40503 * 977 % 2 ^ 40 : Nat) : Int) - (if i % 2 = 0 then 2 ^ 39 else 0)
  let f (l : List Int) := FloatArray.mk (l.toArray.map Float.ofInt)
  dotQ24 (f xs) (f ys) 0 0 256 = (xs.zip ys).foldl (fun a (x, y) => a + x * y) 0
#guard
  let xs := (List.range 128).map fun i : Nat => ((i * 2654435761 * 7919 % 2 ^ 49 : Nat) : Int) - (if i % 2 = 0 then 2 ^ 49 - 1 else 0)
  let ts := (List.range 128).map fun i : Nat => (i * 7 + i / 3) % 3
  let tr := ByteArray.mk (ts.toArray.map Nat.toUInt8)
  let (h, l) := split26 (FloatArray.mk (xs.toArray.map Float.ofInt))
  (dot128 tr h l 0 0 0 0 0).toInt = (xs.zip ts).foldl (fun a (x, t) => a + ((t : Int) - 1) * x) 0

end Dsig.Infer.Reference
