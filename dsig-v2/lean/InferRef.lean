import Dsig.Infer.Reference

/-! `infer-ref MODEL TOKENS OUT [N] [--in-bits B]`

Runs the reference computation (`Dsig.Infer.Reference.step`) teacher-forced over the tokens of
`TOKENS` (little-endian `u32`s; the first `N` when given) and writes the logits after each token
to `OUT`: `vocab` little-endian `binary32` values per position, each the `2^-16` integer of the
reference exactly. Progress goes to stderr. `--in-bits B` runs the variant whose projection inputs are
rounded to `B`-bit block scales first (`Config.inBits`).

`MODEL` is the reference model file written by `dreggference-node`'s
`bonsai_engine::probe::write_reference_model` from a Bonsai GGUF (all little-endian):

```
"INFREF01"
u32 × 13: layers d inter vocab nk nv hd convK nh nkv ahd rotDim block
u64 × 2: ε and θ as binary64 bits
per layer: u8 kind (0 delta-net, 1 attention), f32s attn_norm,
  delta-net: proj in (qkv ‖ z), f32s conv ssm_a dt_bias alpha beta ssm_norm, proj ssm_out
  attention: proj in (q,gate interleaved per head ‖ k ‖ v), f32s q_norm k_norm, proj out
  f32s post_norm, proj gate_up (gate ‖ up), proj down
f32s output_norm, proj lm_head, proj embed
f32s: u64 count, count × binary32
proj: u32 n, u32 k, u8 rotated, k × i8 signs when rotated, u64 bytes, PTQ1_0 blocks
```

The rows of `embed` are read through the inverse rotation when its `rotated` byte is set.
-/

open Dsig.Infer.Half Dsig.Infer.Reference

abbrev Rd := ReaderT ByteArray (EStateM String Nat)

def rdBytes (n : Nat) : Rd ByteArray := do
  let d ← read
  let p ← get
  if p + n > d.size then throw s!"model file ends at {d.size}, wanted {p + n}"
  set (p + n)
  return d.extract p (p + n)

def rdUInt (n : Nat) : Rd Nat := do
  let b ← rdBytes n
  return (List.range n).foldr (fun i acc => acc * 256 + (b.get! i).toNat) 0

/-- A `binary64`'s value as `m / 2^e` in lowest terms (`m ≥ 0`, positive finite input). -/
def f64Ratio (bits : Nat) : Nat × Nat :=
  let ex := (bits >>> 52) % 2048
  let m := bits % 2 ^ 52
  let (mm, e) : Nat × Int := if ex = 0 then (m, -1074) else (m + 2 ^ 52, (ex : Int) - 1075)
  if e ≥ 0 then (mm * 2 ^ e.toNat, 0) else
  -- Lowest terms: strip the factors of two the mantissa shares with `2^-e`.
  let tz := min (Nat.log2 (mm &&& (2 ^ 64 - mm % 2 ^ 64) % 2 ^ 64)) (-e).toNat
  (mm >>> tz, (-e).toNat - tz)

#guard f64Ratio 0x416312D000000000 = (10000000, 0)
#guard f64Ratio 0x3FF0000000000000 = (1, 0)
#guard f64Ratio 0x3FE0000000000000 = (1, 1)

def rdF32s : Rd F32 := do
  let n ← rdUInt 8
  let b ← rdBytes (4 * n)
  let bits := (Array.range n).map fun i =>
    (b.get! (4 * i)).toUInt32 ||| ((b.get! (4 * i + 1)).toUInt32 <<< 8) |||
    ((b.get! (4 * i + 2)).toUInt32 <<< 16) ||| ((b.get! (4 * i + 3)).toUInt32 <<< 24)
  return F32.tensor bits

/-- The `t + 1` digits of one `PTQ1_0` block: three strips of bytes, each byte holding five
(or four) base-3 digits read as `⌊3 (b · 3^p mod 256) / 256⌋`. -/
def pushBlock (raw : ByteArray) (base : Nat) (tr : ByteArray) : ByteArray := Id.run do
  let mut tr := tr
  for (off, len, planes) in [(0, 16, 5), (16, 8, 5), (24, 2, 4)] do
    let mut pw : UInt8 := 1
    for _ in [0:planes] do
      for j in [0:len] do
        let digit := raw.get! (base + off + j) * pw
        tr := tr.push ((digit.toNat * 3) >>> 8).toUInt8
      pw := pw * 3
  return tr

def rdProj : Rd Proj := do
  let n ← rdUInt 4
  let k ← rdUInt 4
  let rotated := (← rdUInt 1) ≠ 0
  let negate ← if rotated then do
      let s ← rdBytes k
      pure ((Array.range k).map fun i => s.get! i == 0xFF)
    else pure #[]
  let nb ← rdUInt 8
  let blocks := n * (k / 128)
  if nb ≠ blocks * 28 then throw s!"projection {n}x{k}: {nb} bytes, expected {blocks * 28}"
  let raw ← rdBytes nb
  let mut tr := ByteArray.emptyWithCapacity (blocks * 128)
  let mut sc : Array Int := Array.mkEmpty blocks
  for b in [0:blocks] do
    tr := pushBlock raw (b * 28) tr
    sc := sc.push (toQ24 ((raw.get! (b * 28 + 26)).toUInt16 ||| ((raw.get! (b * 28 + 27)).toUInt16 <<< 8)))
  return { n := n, k := k, trits := tr, scales := sc, rotated := rotated, negate := negate }

def rdModel : Rd Model := do
  let magic ← rdBytes 8
  if magic.toList != "INFREF01".toUTF8.toList then throw "not an INFREF01 file"
  let f ← (List.range 13).mapM fun _ => rdUInt 4
  let (epsM, epsE) := f64Ratio (← rdUInt 8)
  let (theta, te) := f64Ratio (← rdUInt 8)
  if te ≠ 0 then throw "rotary base is not an integer"
  let g (i : Nat) : Nat := f.getD i 0
  let cfg : Config :=
    { layers := g 0, d := g 1, inter := g 2, vocab := g 3, nk := g 4, nv := g 5, hd := g 6
      convK := g 7, nh := g 8, nkv := g 9, ahd := g 10, rotDim := g 11, block := g 12
      epsM := epsM, epsE := epsE, theta := theta }
  let mut layers := #[]
  for _ in [0:cfg.layers] do
    let kind ← rdUInt 1
    let attnNorm ← rdF32s
    let mixer ← if kind = 0 then do
        let inProj ← rdProj
        let conv ← rdF32s
        let ssmA ← rdF32s
        let dtBias ← rdF32s
        let alpha ← rdF32s
        let beta ← rdF32s
        let ssmNorm ← rdF32s
        let ssmOut ← rdProj
        pure (Mixer.gdn inProj conv ssmA dtBias alpha beta ssmNorm ssmOut)
      else do
        let inProj ← rdProj
        let qNorm ← rdF32s
        let kNorm ← rdF32s
        let out ← rdProj
        pure (Mixer.attn inProj qNorm kNorm out)
    let postNorm ← rdF32s
    let gateUp ← rdProj
    let down ← rdProj
    layers := layers.push { attnNorm := attnNorm, mixer := mixer, postNorm := postNorm, gateUp := gateUp, down := down }
  let outNorm ← rdF32s
  let lmHead ← rdProj
  let embed ← rdProj
  return { cfg := cfg, layers := layers, outNorm := outNorm, lmHead := lmHead, embed := embed }

/-- `v / 2^16` as `binary32` bits, rounded to nearest even. -/
def q16Bits (v : Int) : UInt32 :=
  if v = 0 then 0 else
  let a := v.natAbs
  let e := Nat.log2 a
  let (m, e) := if e ≤ 23 then (a <<< (23 - e), e) else
    let m := rneShr a (e - 23)
    if m = 2 ^ 24 then (2 ^ 23, e + 1) else (m, e)
  let s : UInt32 := if v < 0 then 0x80000000 else 0
  s ||| ((e + 127 - 16).toUInt32 <<< 23) ||| (m - 2 ^ 23).toUInt32

def run (mp tp op : String) (lim : Option Nat) (inBits : Nat) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let bytes ← IO.FS.readBinFile mp
  let m ← match (rdModel.run bytes).run 0 with
    | .ok m _ => pure m
    | .error e _ => throw (IO.userError s!"infer-ref: {e}")
  let m := { m with cfg := { m.cfg with inBits := inBits } }
  let c := m.cfg
  IO.eprintln s!"infer-ref: model {c.layers} layers, d {c.d}, vocab {c.vocab}, ε = {c.epsM}/2^{c.epsE}, θ = {c.theta}, loaded in {(← IO.monoMsNow) - t0} ms"
  IO.eprintln s!"infer-ref: census at position 0: {repr (m.census 0)}"
  IO.eprintln s!"infer-ref: census at position 399: {repr (m.census 399)}"
  let t1 ← IO.monoMsNow
  let T := Tables.build ()
  let freqs := ropeFreqs c
  IO.eprintln s!"infer-ref: tables {T.silu.size + T.sigmoid.size + T.softplus.size + T.exp.size + T.expQ24.size} entries in {(← IO.monoMsNow) - t1} ms"
  let tb ← IO.FS.readBinFile tp
  let toks := (List.range (tb.size / 4)).map fun i =>
    (List.range 4).foldr (fun j acc => acc * 256 + (tb.get! (4 * i + j)).toNat) 0
  let toks := lim.elim toks fun n => toks.take n
  let h ← IO.FS.Handle.mk op .write
  let mut st := State.init m
  for tok in toks do
    let t2 ← IO.monoMsNow
    let (st', logits) := step m T freqs st tok
    st := st'
    let mut out := ByteArray.emptyWithCapacity (4 * logits.size)
    let mut best := 0
    for i in [0:logits.size] do
      let b := q16Bits logits[i]!
      out := out.push b.toUInt8 |>.push (b >>> 8).toUInt8 |>.push (b >>> 16).toUInt8 |>.push (b >>> 24).toUInt8
      if logits[i]! > logits[best]! then best := i
    h.write out
    IO.eprintln s!"pos {st.pos - 1} token {tok} argmax {best} ({logits[best]!.toNat / 65536}) {(← IO.monoMsNow) - t2} ms"
  h.flush
  return 0

def main (args : List String) : IO UInt32 :=
  let (bits, args) := match args.idxOf? "--in-bits" with
    | some i => ((args[i + 1]?.bind String.toNat?).getD 0, args.eraseIdx i |>.eraseIdx i)
    | none => (0, args)
  match args with
  | [m, t, o] => run m t o none bits
  | [m, t, o, n] => run m t o n.toNat? bits
  | _ => do
    IO.eprintln "usage: infer-ref MODEL TOKENS OUT [N] [--in-bits B]"
    return 2
