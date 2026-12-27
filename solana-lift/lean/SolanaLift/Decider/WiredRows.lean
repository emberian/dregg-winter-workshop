-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.WiredSpec
import Dsig.Emit.KeccakStateBits

/-!
# SSQBWIR1 rows for the host prover

Each row names the W sources of A, B, C and the four tower coefficients
(K, S, qA, qC) of `wiredGateDefect`. In row order, append each read site
to its source's copy cycle. The public and constant rows and all padding
are explicit. Only the assignments depend on the witness.
-/

namespace SolanaLift.Decider.Wired.Rows

set_option autoImplicit false

abbrev Elem := UInt64 × UInt64 × UInt64
def z : Elem := (0, 0, 0)
def u : Elem := (1, 0, 0)
def nilWire : Nat := 32
def oneWire : Nat := 33

structure Row where
  a : Nat := nilWire
  b : Nat := nilWire
  c : Nat := nilWire
  k : Elem := z
  s : Elem := z
  qa : Elem := z
  qc : Elem := z
  deriving Inhabited

def initial : Array Row :=
  ((Array.replicate 32 {}).push { s := u }).push { s := u, k := u }

def linear (a c : Nat) (weight : Elem := u) (k : Elem := z) : Row :=
  { a, c, k, s := u, qa := u, qc := weight }

def equal (a c : Nat) : Row := { a, c, qa := u, qc := u }

/-- Alternating advice and Boolean checks for one little-endian word. -/
def bits : Array Row × Array Nat := Id.run do
  let mut rows := #[]
  let mut advice := #[]
  for _ in [0:64] do
    advice := advice.push rows.size
    let w := initial.size + rows.size
    rows := (rows.push {}).push { a := w, b := w, qa := u }
  return (rows, advice)

def config (k : Nat) : WiredConfig :=
  let (cranks, queries) := if k ≤ 12 then (5, 27) else if k ≤ 15 then (6, 22) else (8, 17)
  { k, numQueryCranks := cranks, crankQueries := queries }

structure Fixture where
  cfg : WiredConfig
  bitWires : Array Nat
  digest : Nat
  secret : Nat
  rows : Array Row

/-- A fixed test relation for both host proofs and LiteSVM settlement.
The private input times the digest of the frame must equal a nonzero target.
No statement or witness is available when this table is emitted. -/
def fixture (k : Nat) : Fixture := Id.run do
  let cfg := config k
  let mut rows := initial ++ bits.1
  let wires := bits.2.map (initial.size + ·)
  let mut acc := nilWire
  for i in [0:64] do
    rows := rows.push (linear acc wires[i]! (1 <<< i.toUInt64, 0, 0))
    acc := rows.size - 1
  rows := rows.push (equal acc 0)
  rows := rows.push { a := wires[0]!, b := wires[1]!, s := u }
  let bitAnd := rows.size - 1
  rows := rows.push (linear 0 1 u (0x517cc1b727220a95, 7, 11))
  rows := rows.push { a := oneWire, b := bitAnd, c := rows.size - 1, s := u, qc := u }
  for i in [0:32] do
    let prev := rows.size - 1
    rows := rows.push (linear i ((i + 13) % 32) u (i.toUInt64 + 7, 1, 0))
    rows := rows.push { a := prev, b := prev, c := prev + 1, s := u, qc := u }
  for _ in [0:(cfg.numRows - rows.size - 4) / 2] do
    let r := rows.size
    let far := initial.size + (r.toUInt32 * 2654435761).toNat % (r - initial.size)
    rows := rows.push (linear (r % 32) far u (r.toUInt64 ^^^ 0xdeadbeef, r.toUInt64, 3))
    rows := rows.push { a := r - 1, b := r - 1, c := r, s := u, qc := u }
  let digest := rows.size - 1
  let secret := rows.size
  rows := rows.push {}
  rows := rows.push { a := secret, b := digest, k := (0x9e3779b97f4a7c15, 0xfeedfacecafebabe, 17 + k.toUInt64) }
  return { cfg, bitWires := wires, digest, secret, rows := rows ++ Array.replicate (cfg.numRows - rows.size) {} }

/-! ## Reusable blocks for Lean's LPROWS04 tables

A block's local wires start with the public and constant wires, then its
arguments, then its own rows. `parameter` names the single row (if any)
whose K is supplied by the source row's kappa. -/

structure Block where
  arity : Nat
  rows : Array Row
  parameter : Option Nat := none

def pack (raw : Bool) : Block := Id.run do
  let mut rows := #[]
  let mut acc := initial.size
  for i in [1:64] do
    let w := if raw then 1 <<< i.toUInt64 else
      SolanaLift.Asm.word (SolanaLift.Asm.psi (Dsig.BinField.GF2_64.ofNat (2 ^ i)))
    rows := rows.push (linear acc (initial.size + i) (w, 0, 0))
    acc := initial.size + 64 + rows.size - 1
  return ⟨64, rows, none⟩

open Dsig.Emit.MlDsa (kn piSrc rhoSrc) in
/-- Keccak-p[1600,12] on 1600 input bits, with the final 1600 rows as outputs.
The order of parity, theta, rho/pi and chi agrees with the streaming trace. -/
def permutation : Block := Id.run do
  let mut rows : Array Row := #[]
  let base := initial.size + 1600
  let mut input := initial.size
  for rc in Dsig.Emit.rc12 do
    let par := base + rows.size
    for i in [0:320] do
      let mut p := input + i
      for y in [1:5] do
        rows := rows.push (linear p (input + i + 320 * y))
        p := base + rows.size - 1
    let parity (x j : Nat) := par + 4 * kn x j + 3
    let d := base + rows.size
    for x in [0:5] do
      for j in [0:64] do
        rows := rows.push (linear (parity ((x + 4) % 5) j) (parity ((x + 1) % 5) ((j + 63) % 64)))
    let rotated := base + rows.size
    for l in [0:25] do
      let src := piSrc l
      for j in [0:64] do
        let i := rhoSrc src j
        rows := rows.push (linear (input + kn src i) (d + kn (src % 5) i))
    input := base + rows.size
    for l in [0:25] do
      for j in [0:64] do
        let lane (t : Nat) := rotated + kn ((l + t) % 5 + 5 * (l / 5)) j
        let k := if l == 0 && rc.toNat.testBit j then u else z
        rows := rows.push { a := lane 2, b := lane 1, c := lane 0, k, s := u, qa := u, qc := u }
  return ⟨1600, rows, none⟩

/-- The sixteen specializations of a source product according to whether
it saves W, the product vanishes, and either addend is absent. -/
def product (mask : Nat) : Block :=
  let s := if mask.testBit 0 then u else z
  let x := initial.size
  if mask.testBit 1 then
    ⟨4, #[{ a := x + 2, c := x + 3, s, qa := u, qc := u }], some 0⟩
  else
    let last (c : Nat) : Row := { a := x, b := x + 1, c, s, qc := u }
    if mask.testBit 3 then ⟨4, #[last (x + 2)], some 0⟩
    else if mask.testBit 2 then ⟨4, #[last (x + 3)], some 0⟩
    else ⟨4, #[linear (x + 2) (x + 3), last (x + 4)], some 1⟩

def nativeBlocks : Array Block :=
  let x := initial.size
  #[⟨0, initial, none⟩, ⟨0, #[{}], none⟩, ⟨0, bits.1, none⟩,
    ⟨2, #[linear x (x + 1)], none⟩, permutation, pack true, pack false,
    ⟨3, #[linear x (x + 1) (0, 1, 0), linear (x + 3) (x + 2) (0, 0, 1)], some 0⟩,
    ⟨2, #[equal x (x + 1)], none⟩,
    ⟨0, #[{ s := u, k := (0, 1, 0) }, { s := u, k := (0, 0, 1) }], none⟩] ++
    (Array.range 16).map product

/-! Serialize SSQBWIR1 rows in little-endian order. Each record has three
u32 reads and four 24-byte elements in the tower basis. -/

private def put32 (buf : ByteArray) (n : Nat) : ByteArray :=
  let w := n.toUInt32
  (((buf.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8

private def put64 (buf : ByteArray) (w : UInt64) : ByteArray :=
  put32 (put32 buf w.toNat) (w >>> 32).toNat

private def putElem (buf : ByteArray) (e : Elem) : ByteArray :=
  put64 (put64 (put64 buf e.1) e.2.1) e.2.2

private def putRows (buf : ByteArray) (rows : Array Row) : ByteArray := Id.run do
  let mut b := buf
  for r in rows do
    b := put32 (put32 (put32 b r.a) r.b) r.c
    b := putElem (putElem (putElem (putElem b r.k) r.s) r.qa) r.qc
  return b

def write (dir : String) : IO Unit := do
  IO.FS.createDirAll dir
  for k in [10, 11, 14, 17, 18] do
    let f := fixture k
    unless f.cfg.ok && f.rows.size == f.cfg.numRows && f.bitWires.size == 64 do
      throw (IO.userError s!"bad SSQBWIR1 fixture for k={k}")
    let mut buf := "SSQROWS1".toUTF8 ++ ByteArray.mk f.cfg.toBytes.toArray
    for i in f.bitWires do buf := put32 buf i
    buf := put32 (put32 buf f.digest) f.secret
    IO.FS.writeBinFile s!"{dir}/k{k}.rows" (putRows buf f.rows)
  -- Advice offsets in bit order, then the number of nonlinear rows per permutation.
  let mut buf := "SSQNAT01".toUTF8
  for i in bits.2 do buf := put32 buf i
  buf := put32 buf (permutation.rows.filter fun r => r.b != nilWire).size
  for block in nativeBlocks do
    buf := put32 (put32 (put32 buf block.arity) block.rows.size) (block.parameter.map (· + 1) |>.getD 0)
    buf := putRows buf block.rows
  IO.FS.writeBinFile s!"{dir}/native.rows" buf

end SolanaLift.Decider.Wired.Rows
