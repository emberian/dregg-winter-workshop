/-! # FIPS 204 ML-DSA-65 verification (specification)

`ML-DSA.Verify_internal` (Algorithm 8) for the ML-DSA-65 parameter set of Table 1, with the
SHAKE functions of FIPS 202 over Keccak-f[1600].

Polynomials are arrays of 256 coefficients in `[0, q)` (`Poly`).
`verifyDecoded` is Algorithm 8 after `pkDecode`/`sigDecode` and after `ExpandA`, `tr` and `mu`:
it takes `A_hat`, `t1`, `mu` and the decoded signature `(c_tilde, z, h)`. `verifyInternal` is the
byte-level algorithm and is `verifyDecoded` on the decoded inputs.

Two loops of FIPS 204 read an unbounded SHAKE stream. Here they read a fixed prefix and fail when
it is exhausted: `sampleInBall blocks` reads `blocks` rate blocks of SHAKE256, `rejNttPoly` reads
six rate blocks of SHAKE128. When the prefix suffices the result is the one FIPS 204 computes.
-/
namespace Dsig.Emit.MlDsa

set_option autoImplicit false

/-! ## Keccak-f[1600] and SHAKE (FIPS 202) -/

def keccakRC : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Rotation offsets of `rho`, indexed by `x + 5 y`. -/
def keccakRho : Array UInt64 := #[
  0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

def rotl64 (x r : UInt64) : UInt64 := if r = 0 then x else (x <<< r) ||| (x >>> (64 - r))

/-- One round `iota ∘ chi ∘ pi ∘ rho ∘ theta` on 25 lanes indexed by `x + 5 y`. -/
def keccakRound (a : Array UInt64) (rc : UInt64) : Array UInt64 :=
  let c := Array.ofFn (n := 5) fun x =>
    a[x.val]! ^^^ a[x.val + 5]! ^^^ a[x.val + 10]! ^^^ a[x.val + 15]! ^^^ a[x.val + 20]!
  let d := Array.ofFn (n := 5) fun x => c[(x.val + 4) % 5]! ^^^ rotl64 c[(x.val + 1) % 5]! 1
  let a := Array.ofFn (n := 25) fun i => a[i.val]! ^^^ d[i.val % 5]!
  let b := Array.ofFn (n := 25) fun i =>
    let src := (i.val % 5 + 3 * (i.val / 5)) % 5 + 5 * (i.val % 5)
    rotl64 a[src]! keccakRho[src]!
  let e := Array.ofFn (n := 25) fun i =>
    let y := 5 * (i.val / 5)
    b[i.val]! ^^^ (~~~ b[(i.val + 1) % 5 + y]! &&& b[(i.val + 2) % 5 + y]!)
  e.set! 0 (e[0]! ^^^ rc)

/-- Keccak-f[1600] (FIPS 202 Algorithm 7 with 24 rounds). -/
def keccakF (a : Array UInt64) : Array UInt64 := keccakRC.foldl keccakRound a

def zeroState : Array UInt64 := Array.replicate 25 0

/-- XOR the bytes `bs` into the state from byte position `0`, little-endian within a lane. -/
def xorBytes (st : Array UInt64) (bs : List UInt8) : Array UInt64 :=
  (bs.zipIdx).foldl (fun st (b, i) =>
    st.set! (i / 8) (st[i / 8]! ^^^ (b.toUInt64 <<< (8 * (i % 8)).toUInt64))) st

def stateByte (st : Array UInt64) (i : Nat) : UInt8 :=
  (st[i / 8]! >>> (8 * (i % 8)).toUInt64).toUInt8

/-- `msg || 0x1F || 0* || 0x80`, a multiple of `rate` bytes (SHAKE domain separation and
    `pad10*1`). -/
def shakePad (rate : Nat) (msg : List UInt8) : List UInt8 :=
  let fill := rate - 1 - msg.length % rate
  if fill = 0 then msg ++ [0x9F] else msg ++ [0x1F] ++ List.replicate (fill - 1) 0 ++ [0x80]

def chunks {α : Type} (n : Nat) (xs : List α) : List (List α) :=
  (List.range (xs.length / n)).map fun i => (xs.drop (n * i)).take n

/-- The state after absorbing the padded message. -/
def shakeAbsorb (rate : Nat) (msg : List UInt8) : Array UInt64 :=
  (chunks rate (shakePad rate msg)).foldl (fun st blk => keccakF (xorBytes st blk)) zeroState

/-- `blocks` rate blocks of output. -/
def shakeSqueeze (rate : Nat) (st : Array UInt64) : Nat → List UInt8
  | 0 => []
  | n + 1 => (List.range rate).map (stateByte st) ++ shakeSqueeze rate (keccakF st) n

def shake (rate : Nat) (msg : List UInt8) (outLen : Nat) : List UInt8 :=
  (shakeSqueeze rate (shakeAbsorb rate msg) ((outLen + rate - 1) / rate)).take outLen

def shake128 : List UInt8 → Nat → List UInt8 := shake 168
def shake256 : List UInt8 → Nat → List UInt8 := shake 136

def hexNibble (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87 else 0

def hexBytes (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * hexNibble a + hexNibble b) :: go rest
    | _ => []
  go s.toList

#guard shake128 [] 32 == hexBytes "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"
#guard shake256 [] 32 == hexBytes "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
-- hashlib: `shake_256(bytes(range(256)) * 2).hexdigest(400)[-64:]` and `shake_256(bytes(range(136)))`.
#guard (shake256 ((List.range 512).map UInt8.ofNat) 400).drop 368 ==
  hexBytes "7c2c81aeb75ef26dbceca2e57798cb51e083e7e83b2fd42354031cbfb4f49bfc"
#guard shake256 ((List.range 136).map UInt8.ofNat) 16 == hexBytes "b7ff4073b3f5a8eabd6e17705ca7f676"

/-! ## Parameters (Table 1, ML-DSA-65) -/

def q : Nat := 8380417
def dBits : Nat := 13
def tau : Nat := 49
def gamma1 : Nat := 2 ^ 19
def gamma2 : Nat := 261888
def kRows : Nat := 6
def lCols : Nat := 5
def beta : Nat := 196
def omega : Nat := 55
def ctildeBytes : Nat := 48

#guard gamma2 * 32 == q - 1 && beta == tau * 4

/-! ## Polynomials -/

/-- A polynomial of `R_q`: its 256 coefficients, read with `getD · 0`. -/
abbrev Poly : Type := Array Nat

/-- The polynomial with coefficients `f 0 .. f 255`. -/
def tab (f : Nat → Nat) : Poly := (Array.range 256).map f

theorem tab_getD (f : Nat → Nat) {j : Nat} (h : j < 256) : (tab f).getD j 0 = f j := by
  simp [tab, Array.getD, h]

/-! ## NTT (Algorithms 41, 42, 43) -/

def bitRev8 (m : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc + ((m >>> i) % 2) <<< (7 - i)) 0

/-- `zetas[m] = 1753^BitRev8(m) mod q` (Appendix B). -/
def zeta (m : Nat) : Nat := 1753 ^ bitRev8 m % q

#guard zeta 0 == 1 && zeta 1 == 4808194 && zeta 2 == 3765607

theorem zeta_lt (m : Nat) : zeta m < q := Nat.mod_lt _ (by decide)

/-- Coefficient `j` after layer `l` of Algorithm 41 (`len = 128 / 2^l`, zeta index
    `2^l + j / (2 len)`), from the coefficients `f` before it. -/
def nttStep (l : Nat) (f : Nat → Nat) (j : Nat) : Nat :=
  let len := 128 >>> l
  let z := zeta (2 ^ l + j / (2 * len))
  if j % (2 * len) < len then (f j + z * f (j + len)) % q
  else (f (j - len) + (q - z * f j % q)) % q

def nttLayer (l : Nat) (a : Poly) : Poly := tab (nttStep l fun j => a.getD j 0)

/-- The first `n` layers of Algorithm 41. -/
def nttUpTo : Nat → Poly → Poly
  | 0, a => a
  | l + 1, a => nttLayer l (nttUpTo l a)

/-- Algorithm 41 `NTT`. -/
def ntt (a : Poly) : Poly := nttUpTo 8 a

/-- Coefficient `j` after layer `l` of Algorithm 42 (`len = 2^l`, zeta index
    `256 / len - 1 - j / (2 len)`, multiplier `-zetas[m]`). -/
def invNttStep (l : Nat) (f : Nat → Nat) (j : Nat) : Nat :=
  let len := 1 <<< l
  let z := q - zeta (256 / len - 1 - j / (2 * len))
  if j % (2 * len) < len then (f j + f (j + len)) % q
  else z * ((f (j - len) + (q - f j % q)) % q) % q

def invNttLayer (l : Nat) (a : Poly) : Poly := tab (invNttStep l fun j => a.getD j 0)

def invNttUpTo : Nat → Poly → Poly
  | 0, a => a
  | l + 1, a => invNttLayer l (invNttUpTo l a)

/-- Algorithm 42 `NTT^{-1}`, with `256^{-1} = 8347681`. -/
def invNtt (a : Poly) : Poly :=
  let b := invNttUpTo 8 a
  tab fun j => 8347681 * b.getD j 0 % q

#guard 8347681 * 256 % q == 1
#guard invNtt (ntt (tab fun i => (i * 7919 + 3) % q)) == tab fun j => (j * 7919 + 3) % q

/-! ## Rounding (Algorithms 36, 40) -/

/-- Algorithm 36 `Decompose`. -/
def decompose (r : Nat) : Nat × Int :=
  let rp : Int := (r % q : Nat)
  let t : Int := rp % (2 * gamma2 : Nat)
  let r0 : Int := if t > (gamma2 : Nat) then t - (2 * gamma2 : Nat) else t
  if rp - r0 = (q - 1 : Nat) then (0, r0 - 1) else (((rp - r0) / (2 * gamma2 : Nat)).toNat, r0)

/-- Algorithm 40 `UseHint`, `m = (q - 1) / (2 gamma2) = 16`. -/
def useHint (h : Bool) (r : Nat) : Nat :=
  let d := decompose r
  if h then (if d.2 > 0 then (d.1 + 1) % 16 else (d.1 + 15) % 16) else d.1

#guard decompose (q - 1) == (0, -1) && decompose 0 == (0, 0) && decompose gamma2 == (0, 261888)
#guard decompose (gamma2 + 1) == (1, -261887) && useHint true (q - 1) == 15

/-! ## SampleInBall (Algorithm 29) -/

structure SibState where
  /-- The index `i` of Algorithm 29 step 6 that the next accepted byte fills; `256` when done. -/
  i : Nat
  c : Poly

/-- One byte `b` of the stream: rejected when `b > i` (step 8), otherwise `c[i] ← c[b]`,
    `c[b] ← (-1)^{h[i + tau - 256]}` (steps 10, 11) and `i` advances. -/
def sibStep (signs : Nat → Bool) (st : SibState) (b : Nat) : SibState :=
  if st.i ≤ 255 ∧ b ≤ st.i then
    { i := st.i + 1
      c := tab fun x =>
        if x = b then (if signs (st.i + tau - 256) then q - 1 else 1)
        else if x = st.i then st.c.getD b 0 else st.c.getD x 0 }
  else st

def byteBit (bs : List UInt8) (i : Nat) : Bool := (bs.getD (i / 8) 0).toNat >>> (i % 8) % 2 == 1

/-- Algorithm 29 on the first `blocks` rate blocks of `H(c_tilde)`: the first eight bytes are the
    sign bits, the rest the index candidates. `none` when they run out before `i` reaches `256`.
    Coefficients are `0`, `1` or `q - 1`. -/
def sampleInBall (blocks : Nat) (ctilde : List UInt8) : Option Poly :=
  let s := shake256 ctilde (136 * blocks)
  let st := (s.drop 8).foldl (fun st b => sibStep (byteBit s) st b.toNat) ⟨256 - tau, tab fun _ => 0⟩
  if st.i = 256 then some st.c else none

/-! ## Verification (Algorithm 8) -/

def sumRange (n : Nat) (f : Nat → Nat) : Nat := (List.range n).foldl (fun acc i => acc + f i) 0

/-- `z mod q` of a centered coefficient. -/
def zModQ (z : Int) : Nat := (z % (q : Nat)).toNat

/-- Coefficient `j` of row `r` of `A_hat ∘ NTT(z) - NTT(c) ∘ NTT(t1 · 2^d)`, from the transformed
    operands. -/
def wHatCoeff (aHat : Nat → Nat → Nat → Nat) (zHat : Nat → Nat → Nat) (cHat tHat : Nat → Nat)
    (r j : Nat) : Nat :=
  (sumRange lCols (fun s => aHat r s j * zHat s j) + (q - cHat j * tHat j % q)) % q

/-- Algorithm 8 step 9, row `r`: `NTT^{-1}(A_hat ∘ NTT(z) - NTT(c) ∘ NTT(t1 · 2^d))`. -/
def wApprox (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (c : Poly)
    (z : Nat → Nat → Int) (r : Nat) : Poly :=
  let cHat := ntt c
  let zHat := (Array.range lCols).map fun s => ntt (tab fun j => zModQ (z s j))
  let tHat := ntt (tab fun j => t1 r j * 2 ^ dBits % q)
  invNtt <| tab <| wHatCoeff aHat (fun s j => (zHat.getD s #[]).getD j 0)
    (fun j => cHat.getD j 0) (fun j => tHat.getD j 0) r

/-- Algorithm 28 `w1Encode`: four bits per coefficient, coefficient `256 r + j` at bit
    `4 (256 r + j)`. -/
def w1Encode (w1 : Nat → Nat → Nat) : List UInt8 :=
  (List.range (kRows * 128)).map fun n =>
    UInt8.ofNat (w1 (n / 128) (2 * (n % 128)) + 16 * w1 (n / 128) (2 * (n % 128) + 1))

/-- `||z||_∞ < gamma1 - beta` (Algorithm 8 step 13). -/
def zNormOk (z : Nat → Nat → Int) : Bool :=
  (List.range lCols).all fun s => (List.range 256).all fun j =>
    decide (-((gamma1 - beta : Nat) : Int) < z s j ∧ z s j < ((gamma1 - beta : Nat) : Int))

/-- Number of ones of the hint. `sigDecode` (Algorithm 21) yields exactly the hints with at most
    `omega` ones. -/
def hintWeight (h : Nat → Nat → Bool) : Nat :=
  sumRange kRows fun r => sumRange 256 fun j => if h r j then 1 else 0

/-- `w1' = UseHint(h, w'_approx)` (Algorithm 8 step 10) for the challenge polynomial `c`, one
    polynomial per row. -/
def w1Of (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (c : Poly)
    (z : Nat → Nat → Int) (h : Nat → Nat → Bool) : Array Poly :=
  (Array.range kRows).map fun r =>
    let w := wApprox aHat t1 c z r
    tab fun j => useHint (h r j) (w.getD j 0)

/-- Algorithm 8 steps 8 to 13 on decoded inputs, with `A_hat = ExpandA(rho)` and `mu` given. -/
def verifyDecoded (blocks : Nat) (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat)
    (mu : List UInt8) (ctilde : List UInt8) (z : Nat → Nat → Int) (h : Nat → Nat → Bool) : Bool :=
  match sampleInBall blocks ctilde with
  | none => false
  | some c =>
    let w1 := w1Of aHat t1 c z h
    zNormOk z && decide (hintWeight h ≤ omega) &&
      (ctilde.length == ctildeBytes && shake256 (mu ++ w1Encode fun r j => (w1.getD r #[]).getD j 0) ctildeBytes == ctilde)

/-! ## Byte-level decoding (Algorithms 14, 18, 19, 21, 23, 27, 30, 32) -/

def readBits (bs : Array UInt8) (off width : Nat) : Nat :=
  sumRange width fun k => ((bs.getD ((off + k) / 8) 0).toNat >>> ((off + k) % 8) % 2) <<< k

/-- Algorithm 30 `RejNTTPoly(rho || s || r)` on six rate blocks of SHAKE128. -/
def rejNttPoly (rho : List UInt8) (r s : Nat) : Option (Array Nat) :=
  let g := (shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).toArray
  let acc := (List.range 336).foldl (fun (acc : Array Nat) i =>
    let v := readBits g (24 * i) 23
    if acc.size < 256 ∧ v < q then acc.push v else acc) #[]
  if acc.size = 256 then some acc else none

/-- Algorithm 32 `ExpandA`. -/
def expandA (rho : List UInt8) : Option (Nat → Nat → Nat → Nat) :=
  let polys := (List.range (kRows * lCols)).map fun n => rejNttPoly rho (n / lCols) (n % lCols)
  if polys.all Option.isSome then
    let a := (polys.map fun p => p.getD #[]).toArray
    some fun r s j => (a.getD (r * lCols + s) #[]).getD j 0
  else none

/-- Algorithm 21 `HintBitUnpack`. -/
def hintBitUnpack (y : Array UInt8) : Option (Nat → Nat → Bool) :=
  let step := fun (st : Option (Nat × List (Nat × Nat))) (i : Nat) =>
    st.bind fun (index, ones) =>
      let stop := (y.getD (omega + i) 0).toNat
      if stop < index ∨ stop > omega then none
      else
        let idx := (List.range (stop - index)).map fun n => (y.getD (index + n) 0).toNat
        if (List.range (idx.length - 1)).all fun n => idx.getD n 0 < idx.getD (n + 1) 0 then
          some (stop, ones ++ idx.map fun j => (i, j))
        else none
  ((List.range kRows).foldl step (some (0, []))).bind fun (index, ones) =>
    if (List.range (omega - index)).all fun n => y.getD (index + n) 0 == 0 then
      some fun r j => ones.contains (r, j)
    else none

/-- Algorithm 8 `ML-DSA.Verify_internal(pk, M', sigma)`. -/
def verifyInternal (blocks : Nat) (pk mPrime sig : List UInt8) : Bool :=
  if pk.length ≠ 1952 ∨ sig.length ≠ 3309 then false
  else
    let pkA := pk.toArray
    let sigA := sig.toArray
    let t1 := fun r j => readBits pkA (8 * 32 + 10 * (256 * r + j)) 10
    let z := fun s j => ((gamma1 : Nat) : Int) - (readBits sigA (8 * 48 + 20 * (256 * s + j)) 20 : Nat)
    match expandA (pk.take 32), hintBitUnpack (sigA.extract (48 + lCols * 640) 3309) with
    | some aHat, some h =>
      let mu := shake256 (shake256 pk 64 ++ mPrime) 64
      verifyDecoded blocks aHat t1 mu (sig.take 48) z h
    | _, _ => false

/-- Algorithm 3 `ML-DSA.Verify` (pure, `|ctx| ≤ 255`). -/
def verify (blocks : Nat) (pk msg ctx sig : List UInt8) : Bool :=
  decide (ctx.length ≤ 255) &&
    verifyInternal blocks pk ([0, UInt8.ofNat ctx.length] ++ ctx ++ msg) sig

end Dsig.Emit.MlDsa
