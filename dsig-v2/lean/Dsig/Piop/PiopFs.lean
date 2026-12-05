/-
# `Dsig.Piop.PiopFs` — the Fiat-Shamir channel of the PIOP verifier

The channel `Dsig.Piop.Verifier.verify` runs on in Rust: `proof::Reader` over the proof bytes
and `dsig_field::Transcript`, a TurboSHAKE256 duplex. A challenge block is
`TurboSHAKE256(absorbed, 0x1C, 136)`; the bytes `"squeeze" ‖ block` are then absorbed raw.
Messages are framed `len(label) ‖ label ‖ len(data) ‖ data` (8-byte little-endian lengths).
A base challenge is a 61-bit little-endian word below `p` (rejection sampling); an `Ext5`
challenge is five of them, `c0` first.

This file is only used by the differential KAT (`PiopKat.lean`); no theorem depends on it.
-/
import Dsig.Piop.PiopVerifier
import Dsig.Piop.Ext5Inv
import Dsig.Emit.DcborEmit
import Dsig.Ir.SecondPhase

namespace Dsig.Piop.PiopFs

open Dsig.Ir Dsig.Piop.Verifier

set_option autoImplicit false

def le64 (n : Nat) : List UInt8 := (List.range 8).map (fun i => ((n >>> (8 * i)) % 256).toUInt8)

def leNat (bs : List UInt8) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- The transcript and the unread proof bytes. -/
structure FsSt where
  absorbed : Array UInt8
  buf : List UInt8
  proof : List UInt8

def absorb (s : FsSt) (label data : List UInt8) : FsSt :=
  { s with absorbed := s.absorbed ++ (le64 label.length ++ label ++ le64 data.length ++ data).toArray,
           buf := [] }

def refill (s : FsSt) : FsSt :=
  let block := Dsig.Emit.turboShake256List s.absorbed.toList 0x1C 136
  { s with absorbed := s.absorbed ++ ("squeeze".toUTF8.toList ++ block).toArray, buf := block }

def nextU64 (s : FsSt) : Nat × FsSt :=
  let s := if s.buf.length < 8 then refill s else s
  (leNat (s.buf.take 8), { s with buf := s.buf.drop 8 })

def challengeFp : Nat → FsSt → Except Err (Fp61 × FsSt)
  | 0, _ => .error (.parse "sampling")
  | fuel + 1, s =>
    let (v, s) := nextU64 s
    let v := v % 2 ^ 61
    if h : v < p61 then .ok (⟨v, h⟩, s) else challengeFp fuel s

def challengeExt (s : FsSt) : Except Err (Ext5 × FsSt) := do
  let (a, s) ← challengeFp 64 s
  let (b, s) ← challengeFp 64 s
  let (c, s) ← challengeFp 64 s
  let (d, s) ← challengeFp 64 s
  let (e, s) ← challengeFp 64 s
  .ok (⟨a, b, c, d, e⟩, s)

def take (s : FsSt) (n : Nat) : Except Err (List UInt8 × FsSt) :=
  if n ≤ s.proof.length then .ok (s.proof.take n, { s with proof := s.proof.drop n })
  else .error (.parse "truncated")

def decodeFp (bs : List UInt8) : Except Err Fp61 :=
  let v := leNat bs
  if h : v < p61 then .ok ⟨v, h⟩ else .error (.parse "noncanonical")

def decodeExt (bs : List UInt8) : Except Err Ext5 := do
  let a ← decodeFp (bs.take 8)
  let b ← decodeFp ((bs.drop 8).take 8)
  let c ← decodeFp ((bs.drop 16).take 8)
  let d ← decodeFp ((bs.drop 24).take 8)
  let e ← decodeFp ((bs.drop 32).take 8)
  .ok ⟨a, b, c, d, e⟩

def decodeExts : Nat → List UInt8 → Except Err (List Ext5)
  | 0, _ => .ok []
  | n + 1, bs => do
    let x ← decodeExt (bs.take 40)
    let xs ← decodeExts n (bs.drop 40)
    .ok (x :: xs)

def labelCommit : List UInt8 := "dsig-piop/commit".toUTF8.toList

def fsChan : Chan Ext5 FsSt where
  recv s label n := do
    let (raw, s) ← take s (40 * n)
    let vals ← decodeExts n raw
    .ok (vals, absorb s label raw)
  blob s := do
    let (lenB, s) ← take s 4
    let len := leNat lenB
    if len > 2 ^ 20 then throw (.parse "commitment")
    let (bytes, s) ← take s len
    .ok (absorb s labelCommit bytes)
  draw := challengeExt
  finish s := if s.proof.isEmpty then .ok () else .error (.parse "trailing")

/-- `Transcript::new(protocol)` and `protocol::bind_statement`: the descriptor pin, the deferred
list (when nonempty), and every public column that is neither deferred nor in the second phase
(absorbed after the second-phase challenge, `ZkVerifier.phase2Z`). -/
def initState (protocol : List UInt8) (descBytes : List UInt8) (d : CanonicalDescriptor)
    (pub : TableAssignment) (deferred : List (Nat × Nat)) (proof : List UInt8) : FsSt :=
  let s : FsSt := ⟨#[], [], proof⟩
  let s := absorb s "dsig-v2/transcript".toUTF8.toList protocol
  let s := absorb s "dsig-piop/v1/statement".toUTF8.toList
    (Dsig.Emit.turboShake256List descBytes 0x21 32)
  let s := if deferred.isEmpty then s else absorb s "dsig-piop/deferred".toUTF8.toList
    (deferred.flatMap (fun (ti, ci) => le64 ti ++ le64 ci))
  d.tables.zipIdx.foldl (fun s (t, ti) => t.columns.zipIdx.foldl (fun s (c, ci) => match c with
    | .pubCol n => if deferred.contains (ti, ci) || isSecondPhase d t.name n then s
        else absorb s "dsig-piop/public".toUTF8.toList (((List.range (2 ^ t.logRows)).map (fun j => le64 (pub t.name n j).val)).flatten)
    | _ => s) s) s

def ext5Base (a : Fp61) : Ext5 := ⟨a, Fp61.zero, Fp61.zero, Fp61.zero, Fp61.zero⟩

/-- The Lean verdict on a proof (`verify_deferring` with the columns `deferred`). -/
def verifyBytes (protocol descBytes : List UInt8) (d : CanonicalDescriptor) (pub : TableAssignment)
    (deferred : List (Nat × Nat)) (proof : List UInt8) : Except Err (List (Claim Ext5)) :=
  verify ext5Base fsChan d pub deferred (initState protocol descBytes d pub deferred proof)

/-! ## KAT encodings (shared by `PiopKat.lean` and `PiopZkKat.lean`) -/

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def unhex (s : String) : List UInt8 :=
  let cs := s.toList
  (List.range (cs.length / 2)).map (fun i => (16 * hexVal (cs.getD (2 * i) '0') + hexVal (cs.getD (2 * i + 1) '0')).toUInt8)

def hexByte (b : UInt8) : String :=
  let d := fun (n : Nat) => if n < 10 then Char.ofNat (n + 48) else Char.ofNat (n + 87)
  String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

def hexStr (bs : List UInt8) : String := String.join (bs.map hexByte)

def extBytes (a : Ext5) : List UInt8 :=
  le64 a.c0.val ++ le64 a.c1.val ++ le64 a.c2.val ++ le64 a.c3.val ++ le64 a.c4.val

/-- `ti.ci=v,v,…;…` as a table assignment by table and column name. -/
def parsePub (d : CanonicalDescriptor) (s : String) : TableAssignment :=
  let entries : List (String × String × List Fp61) :=
    if s == "-" then [] else (s.splitOn ";").filterMap (fun e =>
      match e.splitOn "=" with
      | [key, vals] => match key.splitOn "." with
        | [ti, ci] =>
          let t := d.tables.getD ti.toNat! ⟨"", 0, []⟩
          let c := (t.columns.getD ci.toNat! (.committed "")).name
          some (t.name, c, (vals.splitOn ",").map (fun v => Fp61.ofNat v.toNat!))
        | _ => none
      | _ => none)
  fun tn cn j => match entries.find? (fun e => e.1 == tn && e.2.1 == cn) with
    | some (_, _, vs) => vs.getD j (Fp61.ofNat 0)
    | none => Fp61.ofNat 0

end Dsig.Piop.PiopFs
