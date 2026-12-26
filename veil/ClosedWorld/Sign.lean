-- SPDX-License-Identifier: AGPL-3.0-or-later
import Svm.Spec.Crypto.Sha512
import Svm.Spec.Bytes

/-!
# Signatures for the people of a search

Ed25519 signing, over the integers modulo `2 ^ 255 - 19`, so that who is in a search can sign: a committee's members, the holders of keys, a staker. Nothing rests on it: what a signature is worth is for the
runtime's own check of it (`Svm.Precompile`), and one made wrongly is refused there.
-/

namespace ClosedWorld.Sign
open Svm

set_option autoImplicit false

def p : Nat := 2 ^ 255 - 19
def order : Nat := 2 ^ 252 + 27742317777372353535851937790883648493
def inv (a : Nat) : Nat := Nat.powMod a (p - 2) p
def d : Nat := (p - 121665) * inv 121666 % p

/-- `x`, `y`, `z` and `t` with `x y = z t`. -/
structure Pt where
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  deriving Inhabited

def Pt.add (a b : Pt) : Pt :=
  let A := (a.y + p - a.x) * (b.y + p - b.x) % p
  let B := (a.y + a.x) * (b.y + b.x) % p
  let C := 2 * d * (a.t * b.t % p) % p
  let D := 2 * a.z * b.z % p
  let (E, F, G, H) := (B + p - A, D + p - C, D + C, B + A)
  ⟨E * F % p, G * H % p, F * G % p, E * H % p⟩

def base : Pt :=
  let y := 4 * inv 5 % p
  let x := 15112221349535400772501151409588531511454012693041857206046113283949847762202
  ⟨x, y, 1, x * y % p⟩

/-- The doublings of the base, which every product takes some of. -/
def doubles : Array Pt := ((List.range 256).foldl (fun (a, q) _ => (a.push q, q.add q)) ((#[] : Array Pt), base)).1
def mul (k : Nat) : Pt := (List.range 256).foldl (fun r i => if k.testBit i then r.add doubles[i]! else r) ⟨0, 1, 1, 0⟩

def packed (a : Pt) : ByteArray :=
  let z := inv a.z
  Bytes.le 32 (a.y * z % p + a.x * z % p % 2 * 2 ^ 255)

def number (b : ByteArray) : Nat := b.data.foldr (fun x n => 256 * n + x.toNat) 0

/-- Who has the secret scalar `k`. -/
structure Signer where
  secret : Nat
  key : ByteArray
  deriving Inhabited

def signer (k : Nat) : Signer := ⟨k, packed (mul k)⟩

def Signer.sign (s : Signer) (m : ByteArray) : ByteArray :=
  let r := number (Crypto.Sha512.hash (Bytes.le 32 s.secret ++ m)) % order
  let R := packed (mul r)
  R ++ Bytes.le 32 ((r + number (Crypto.Sha512.hash (R ++ s.key ++ m)) % order * s.secret) % order)

/-- What the runtime's program for signatures is given: each of these said by who signs it. -/
def shown (said : List (Signer × ByteArray)) : ByteArray :=
  let first := 2 + 14 * said.length
  let (head, body) := said.foldl (fun (head, body) (s, m) =>
    let at_ := first + body.size
    ([at_, 0xffff, at_ + 64, 0xffff, at_ + 96, m.size, 0xffff].foldl (fun b n => b ++ Bytes.le 2 n) head, body ++ s.sign m ++ s.key ++ m)) (⟨#[said.length.toUInt8, 0]⟩, ByteArray.empty)
  head ++ body

end ClosedWorld.Sign
