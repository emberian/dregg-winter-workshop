import PanZk.Passkey.WebAuthnSlab

/-! # An honest trace for `webauthnSlab`, and the checks that the circuit is not vacuous

`webauthn_slab_refines` is a statement about satisfying traces, so it says nothing unless some
trace satisfies the rows. `honest sh ad cdj` builds the trace of an `authenticatorData` and a
`clientDataJSON`: it fills each chain's message words and runs every compression, writing each
carry and product word the rows name. It is also the specification of a witness builder.

The `#guard`s at the end evaluate it on one shape (a 132-byte `clientDataJSON`, three blocks):
every row holds for an honest assertion and the digest words are
`SHA-256(authenticatorData ‖ SHA-256(clientDataJSON))`; and a row fails when the user-present
flag is clear, user verification is missing, `BS` is set without `BE`, an extension flag is set,
the counter does not exceed the stored one, the RP ID hash differs, or the prefix differs.
These are evaluations, not theorems: completeness for every shape is not proved.
-/

namespace PanZk.Passkey.WebAuthnSlab.Witness

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Emit.RealCrypto (shaH0)
open PanZk.Passkey.Sha256Slab PanZk.Passkey.Sha256Words PanZk.Passkey.Sha256Chain PanZk.Passkey.WebAuthnSlab

set_option autoImplicit false

/-- A trace under construction. -/
abbrev Tr := Array (BitVec 64)

/-- The trace as a word function. -/
def rd (t : Tr) : Nat → BitVec 64 := fun i => t.getD i 0#64

def ev (t : Tr) (l : SlabLin) : BitVec 64 := l.eval (rd t)

def put (t : Tr) (i : Nat) (v : BitVec 64) : Tr := t.setIfInBounds i v

/-- The carry word of `x + y`: bit `i` is the carry out of bit `i`. -/
def carries (x y : BitVec 64) : BitVec 64 :=
  (((x + y) ^^^ x ^^^ y) >>> 1) ||| (if x.toNat + y.toNat ≥ 2 ^ 64 then 1#64 <<< 63 else 0#64)

/-- Write the carry word of `addRow a b c`. -/
def doAdd (t : Tr) (a b : SlabLin) (c : Nat) : Tr := put t c (carries (ev t a) (ev t b))

/-- Write the product word of a row `(x ∧ y) ⊕ word i = 0`. -/
def doAnd (t : Tr) (x y : SlabLin) (i : Nat) : Tr := put t i (ev t x &&& ev t y)

def fillSched (b : Nat) (t : Tr) : Tr :=
  (List.range 48).foldl (fun t n =>
    let t := doAdd t (smallS1L (wIdx b (n + 14))) (wd (wIdx b (n + 9))) (scIdx b n 0)
    let t := doAdd t (sched1 b n) (smallS0L (wIdx b (n + 1))) (scIdx b n 1)
    let t := doAdd t (sched2 b n) (wd (wIdx b n)) (scIdx b n 2)
    put t (wIdx b (n + 16)) (ev t (sched3 b n))) t

def fillRounds (b : Nat) (t : Tr) : Tr :=
  (List.range 64).foldl (fun t r =>
    let t := doAnd t (wd (eIdx b (r + 3))) ((wd (eIdx b (r + 2))).xor (wd (eIdx b (r + 1)))) (rtIdx b r 0)
    let t := doAnd t ((wd (aIdx b (r + 3))).xor (wd (aIdx b (r + 2))))
      ((wd (aIdx b (r + 2))).xor (wd (aIdx b (r + 1)))) (rtIdx b r 1)
    let t := doAdd t (wd (eIdx b r)) (bigS1L (eIdx b (r + 3))) (rtIdx b r 2)
    let t := doAdd t (rx1 b r) (chL b r) (rtIdx b r 3)
    let t := doAdd t (rx2 b r) (kL r) (rtIdx b r 4)
    let t := doAdd t (rx3 b r) (wd (wIdx b r)) (rtIdx b r 5)
    let t := doAdd t (bigS0L (aIdx b (r + 3))) (majL b r) (rtIdx b r 6)
    let t := doAdd t (t1L b r) (t2L b r) (rtIdx b r 7)
    let t := doAdd t (wd (aIdx b r)) (t1L b r) (rtIdx b r 8)
    let t := put t (aIdx b (r + 4)) (ev t (newAL b r))
    put t (eIdx b (r + 4)) (ev t (newEL b r))) t

def fillOut (b : Nat) (t : Tr) : Tr :=
  (List.range 8).foldl (fun t i =>
    let t := doAdd t (wd (sIdx b 0 i)) (wd (sIdx b 64 i)) (ocIdx b i)
    put t (oIdx b i) (ev t (sumLin (wd (sIdx b 0 i)) (wd (sIdx b 64 i)) (ocIdx b i)))) t

/-- One compression, its chaining value and block already in the trace. -/
def fillCompress (b : Nat) (t : Tr) : Tr := fillOut b (fillRounds b (fillSched b t))

/-- The big-endian word of bytes `4 j .. 4 j + 3`. -/
def wordAt (bs : List UInt8) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (beNat ((bs.drop (4 * j)).take 4))

/-- The `k + 1`-block chain at `base` over the padded message `padded`. -/
def fillChain (base k : Nat) (padded : List UInt8) (t : Tr) : Tr :=
  let t := (List.range (16 * (k + 1))).foldl (fun t j => put t (mIdx base j) (wordAt padded j)) t
  let t := (List.range 8).foldl (fun t i => put t (sIdx base 0 i) (ev t (h0L i))) t
  (List.range (k + 1)).foldl (fun t m =>
    let t := fillCompress (base + 936 * m) t
    if m < k then
      (List.range 8).foldl (fun t i =>
        put t (sIdx (base + 936 * (m + 1)) 0 i) (rd t (oIdx (base + 936 * m) i))) t
    else t) t

/-- The trace of an assertion's `authenticatorData` and `clientDataJSON`. -/
def honest (sh : Shape) (ad cdj : List UInt8) : Tr :=
  let t := Array.replicate (sh.xb + 4) 0#64
  let t := fillChain 0 sh.kc (sha256Pad cdj) t
  let inner := digestBytes (outVec (0 + 936 * sh.kc) (rd t))
  let t := fillChain sh.mb 1 (sha256Pad (ad ++ inner)) t
  let t := doAnd t (shr sh.fw 28) (SlabLin.const 1#64) sh.xb
  let cnt := beNat ((ad.drop 33).take 4)
  let t := put t (sh.xb + 1) (BitVec.ofNat 64 cnt)
  let t := put t (sh.xb + 2) (BitVec.ofNat 64 (cnt - (sh.stored + 1)))
  doAdd t (SlabLin.const (BitVec.ofNat 64 (sh.stored + 1))) (wd (sh.xb + 2)) (sh.xb + 3)

/-- Whether a row holds on a trace. -/
def holds (t : Tr) (r : SlabAndRow) : Bool := ((ev t r.a &&& ev t r.b) ^^^ ev t r.c) == 0#64

/-- Whether every row of the circuit holds on the honest trace. -/
def accepts (sh : Shape) (ad cdj : List UInt8) : Bool :=
  (webauthnRows sh).all (holds (honest sh ad cdj))

/-! ## One shape -/

def demoRp : List UInt8 := sha256 "example.com".toUTF8.toList

def demoPfx : List UInt8 := "{\"type\":\"webauthn.get\",\"challenge\":\"".toUTF8.toList

/-- A 132-byte `clientDataJSON` with the prefix (its tail is filler: the JSON grammar is not this
circuit's check). -/
def demoCdj : List UInt8 := demoPfx ++ List.replicate (132 - demoPfx.length) 0x41

def demoShape : Shape :=
  { cdjLen := 132, pfx := demoPfx, rpHash := demoRp, requireUV := true, stored := 42 }

/-- `authenticatorData` with the given flags and counter. -/
def demoAd (flags : UInt8) (counter : Nat) : List UInt8 := demoRp ++ [flags] ++ beBytes 4 counter

-- The honest assertion (`UP`, `UV`; counter 43 over a stored 42) satisfies every row.
#guard accepts demoShape (demoAd 0x05 43) demoCdj
-- The digest words are the signed digest.
#guard digestBytes (eVec demoShape (rd (honest demoShape (demoAd 0x05 43) demoCdj))) ==
  sha256 (demoAd 0x05 43 ++ sha256 demoCdj)
-- `BE` and `BS` together pass; a large counter passes.
#guard accepts demoShape (demoAd 0x1d 0xfffffffe) demoCdj
-- With a stored counter of zero and no user-verification policy, a zero counter and `UP` alone pass.
#guard accepts { demoShape with requireUV := false, stored := 0 } (demoAd 0x01 0) demoCdj

-- `UP` clear.
#guard !accepts demoShape (demoAd 0x04 43) demoCdj
-- `UV` missing under a policy that requires it.
#guard !accepts demoShape (demoAd 0x01 43) demoCdj
-- `BS` without `BE`.
#guard !accepts demoShape (demoAd 0x15 43) demoCdj
-- `AT`, `ED`.
#guard !accepts demoShape (demoAd 0x45 43) demoCdj
#guard !accepts demoShape (demoAd 0x85 43) demoCdj
-- A counter that does not exceed the stored one.
#guard !accepts demoShape (demoAd 0x05 42) demoCdj
#guard !accepts demoShape (demoAd 0x05 0) demoCdj
-- Another RP ID hash.
#guard !accepts { demoShape with rpHash := sha256 "evil.example".toUTF8.toList } (demoAd 0x05 43) demoCdj
-- A `clientDataJSON` that does not start with the prefix.
#guard !accepts demoShape (demoAd 0x05 43) (List.replicate 132 0x41)

end PanZk.Passkey.WebAuthnSlab.Witness
