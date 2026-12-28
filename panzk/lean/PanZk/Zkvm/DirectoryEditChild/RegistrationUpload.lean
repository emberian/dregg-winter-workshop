-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryEditChild.ReceiptInput
import Dsig.Emit.Sha256Bytes

/-!
# The global name carried by a native escrow upload

The principal signs the living record. The global token uses a different
key and signs the directory statement. Both messages, the fee nullifier,
and the exact DRGNAM02 body are derived here from the same opening.
This covers the lowercase hex form written by the ordinary client, with
no second lease payment. The runtime parser also accepts mixed-case hex.
-/
namespace PanZk.Zkvm.SolanaSquared.DirectoryEditChild.RegistrationUpload

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Canonical d50Zero d50Max400)
open PanZk.Zkvm.MlDsaBook (arrBytes RootsOk)
open PanZk.Zkvm.MlDsa44Book
open Dsig.Emit.MlDsa (shakePad shake256)
open RegistrationInput (Kind Receipts formatted ownerSignature)

set_option autoImplicit false

/-- The fields of a compact living record and its two authorizations.
The pin, blob digest and flags are derived fields, never separate advice. -/
structure Global where
  slot : Word
  key : D50
  seq : Word
  expiry : Word
  nonce : List UInt8
  tag : List UInt8
  ciphertext : List UInt8
  principal : List UInt8
  signature : List UInt8
  token : List UInt8

def scope (inst : Dg) : Dg :=
  ts12Perm32 keccakP12Perm 0x1F (framedBytes (strBytes "solana-squared.names/v1")
    [dgBytes inst ++ List.replicate 18 0])

def home (inst : Dg) : D50 :=
  ts12Perm50 keccakP12Perm 0x1F (framedBytes (strBytes "solana-squared.directory-home/v3")
    [dgBytes (scope inst)])

def Global.owner (g : Global) : Dg := principalPin keccakP12Perm g.principal

def Global.blob (g : Global) : Dg :=
  if g.ciphertext.length ≤ 128 then Dg.zero else
    ts12Perm32 keccakP12Perm 0x1F (strBytes "DRGVPIR/BLOB/v2" ++
      leBytesN 8 (w64 g.ciphertext.length) ++ g.ciphertext)

/-- The 142 inline bytes hold a length, ciphertext and zero padding,
or are entirely zero and followed by the external ciphertext. -/
def Global.tail (g : Global) : List UInt8 :=
  let n := g.ciphertext.length
  if n ≤ 128 then leBytesN 4 (w64 n) ++ g.ciphertext ++ List.replicate (138 - n) 0
  else List.replicate 142 0 ++ g.ciphertext

def Global.record (g : Global) : List UInt8 :=
  [1, 2, if g.ciphertext.length ≤ 128 then 4 else 5, 0] ++ leBytesN 8 g.slot ++
    d50Bytes g.key ++ leBytesN 8 g.seq ++ leBytesN 8 g.expiry ++ dgBytes g.owner ++
    dgBytes g.blob ++ g.nonce ++ g.tag ++ g.tail

/-- Constraints of header() and CompactRecordHeaderRow::check_header.
Placement and lease eligibility are checked separately against state. -/
structure Global.WellFormed (g : Global) : Prop where
  key : Canonical g.key
  low : g.key ≠ d50Zero
  high : g.key ≠ d50Max400
  live : g.seq ≠ 0#64
  owner : g.owner ≠ Dg.zero
  nonce : g.nonce.length = 24
  tag : g.tag.length = 32
  keySize : g.principal.length = pkBytes44
  sigSize : g.signature.length = sigBytes44
  size : 64 ≤ g.ciphertext.length ∧ g.ciphertext.length % 64 = 0 ∧ g.ciphertext.length ≤ 16448
  external : 128 < g.ciphertext.length → g.blob ≠ Dg.zero

def Global.checkHeader (g : Global) : Bool :=
  decide (g.key.g.toNat < 2 ^ 16 ∧ g.key.words ≠ d50Zero.words ∧ g.key.words ≠ d50Max400.words ∧
    g.seq ≠ 0#64 ∧ g.owner ≠ Dg.zero ∧ g.nonce.length = 24 ∧ g.tag.length = 32 ∧
    g.principal.length = pkBytes44 ∧ g.signature.length = sigBytes44 ∧
    (64 ≤ g.ciphertext.length ∧ g.ciphertext.length % 64 = 0 ∧ g.ciphertext.length ≤ 16448) ∧
    (128 < g.ciphertext.length → g.blob ≠ Dg.zero))

theorem Global.wellFormed {g : Global} (ok : g.checkHeader = true) : g.WellFormed := by
  unfold Global.checkHeader at ok
  obtain ⟨canon, low, high, live, pin, nonce, tag, pk, sig, size, ext⟩ := of_decide_eq_true ok
  exact ⟨canon, fun eq => low (congrArg D50.words eq), fun eq => high (congrArg D50.words eq),
    live, pin, nonce, tag, pk, sig, size, ext⟩

theorem Global.record_length {g : Global} (h : g.WellFormed) :
    g.record.length = 340 + if g.ciphertext.length ≤ 128 then 0 else g.ciphertext.length := by
  simp only [Global.record, Global.tail, List.length_append, List.length_nil, List.length_cons,
    leBytesN_length, dgBytes_length, d50Bytes_length, h.nonce, h.tag]
  split <;> simp only [List.length_append, leBytesN_length, List.length_replicate] <;> omega

def Global.message (g : Global) (inst : Dg) : D50 :=
  ts12Perm50 keccakP12Perm 0x1F (framedBytes (strBytes "solana-squared.living-record/v2")
    [dgBytes (scope inst), g.record, []])

def Global.fee (g : Global) (inst : Dg) : Dg :=
  ts12Perm32 keccakP12Perm 0x1F (framedBytes (strBytes "solana-squared.name-use/v2")
    [d50Bytes (g.message inst)])

/-- The SHA-256 bytes cover the complete header and sidecar. -/
def Global.ct (g : Global) : Dg :=
  headDg (bytesToWords (Dsig.Sha256.sha256 g.record))

def Global.statement (g : Global) (inst : Dg) (top : D50) : D50 :=
  hashRegister keccakP12Perm (home inst) top g.key 2#64 g.owner g.ct g.blob g.expiry (g.fee inst)

def Global.certificate (g : Global) : List UInt8 := 2 :: g.token

private def digit (n : Nat) : UInt8 := UInt8.ofNat (if n < 10 then 48 + n else 87 + n)
def hex (bs : List UInt8) : List UInt8 :=
  bs.flatMap fun x => [digit (x.toNat / 16), digit (x.toNat % 16)]

/-- Exact serde field order for Op::Register with lease_payment absent. -/
def encode (record signed token : List UInt8) : List UInt8 :=
  strBytes "DRGNAM02{\"op\":\"register\",\"record\":\"" ++ hex record ++
  strBytes "\",\"signature\":\"" ++ hex signed ++ strBytes "\",\"attestation\":\"" ++
  hex token ++ strBytes "\"}"

def Global.operation (g : Global) := encode g.record (g.principal ++ g.signature) g.token

#guard encode [0, 0x3f] [0xa0] [0xff] ==
  strBytes "DRGNAM02{\"op\":\"register\",\"record\":\"003f\",\"signature\":\"a0\",\"attestation\":\"ff\"}"

/-- Independent principal authorization under OWNER_CONTEXT, required even
when the token comparison will yield a refusal. -/
def Global.Owned (g : Global) (inst : Dg) : Prop :=
  ValidBytes44 g.principal
    (formatted (strBytes "solana-squared.directory-owner/v3") (d50Bytes (g.message inst))) g.signature

/-- Exactly the registration branch of the existing validator. -/
def Global.Authorized (g : Global) (inst : Dg) (top : D50) (mem : Heap) (b : Word)
    (roster : ReceiptRosterVal) : Prop :=
  EditAuthOk keccakP12Perm mem b roster 0#64 2#64 top (g.statement inst top) g.key d50Zero Dg.zero

structure Checked (g : Global) (inst : Dg) (top : D50) (mem : Heap) (b : Word)
    (c : Receipts) (seats : Fin 10 → Word) : Prop where
  shape : g.WellFormed
  owned : g.Owned inst
  topCanonical : Canonical top
  opened : RegistrationInput.opens g.certificate mem b .globalHandle d50Zero c seats = true
  compared : ∃ roots ret, sig44Result false mem b roots [2#64] ret ∧ RootsOk mem roots
  message : shakePad 136 (shake256 (arrBytes mem b 1312) 64 ++
      formatted Kind.globalHandle.ctx (d50Bytes (g.statement inst top))) =
    arrBytes mem (b + w64 aMu44) 272

variable {g : Global} {inst : Dg} {top : D50} {mem : Heap} {b : Word}
  {c : Receipts} {seats : Fin 10 → Word} {roster : ReceiptRosterVal}

/-- The only signature outside the token is the principal's signature on
this record. Require its full verification and the exact padded token message. -/
def inspect (g : Global) (inst : Dg) (top : D50) (mem : Heap) (b : Word)
    (c : Receipts) (seats : Fin 10 → Word) : Bool :=
  g.checkHeader && decide (top.g.toNat < 2 ^ 16) &&
    RegistrationInput.verifyBytes g.principal
      (formatted (strBytes "solana-squared.directory-owner/v3") (d50Bytes (g.message inst))) g.signature &&
    RegistrationInput.opens g.certificate mem b .globalHandle d50Zero c seats &&
    (shakePad 136 (shake256 (arrBytes mem b 1312) 64 ++
      formatted Kind.globalHandle.ctx (d50Bytes (g.statement inst top))) ==
      arrBytes mem (b + w64 aMu44) 272)

theorem checked_of_inspect {roots ret : Word} (ok : inspect g inst top mem b c seats = true)
    (ran : sig44Result false mem b roots [2#64] ret) (table : RootsOk mem roots) :
    Checked g inst top mem b c seats := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨header, canon⟩, principal⟩, cert⟩, pad⟩ := ok
  exact ⟨Global.wellFormed header, (RegistrationInput.verifyBytes_iff _ _ _).mp principal,
    canon, cert, ⟨roots, ret, ran, table⟩, pad⟩

def matchesToken (g : Global) (mem : Heap) (b : Word) : Bool :=
  computed44 mem b == (ownerSignature g.certificate).take ctildeBytes44

/-- The checked challenge is that of the signature in this upload.
A mismatching comparison rules out authorization independently of the
other seats. Failure to obtain a checked comparison proves nothing. -/
theorem Checked.comparison (h : Checked g inst top mem b c seats) :
    g.Authorized inst top mem b roster ↔ matchesToken g mem b = true ∧
      GlobalCertOk keccakP12Perm mem roster top g.key (arrBytes mem b 1312) := by
  obtain ⟨roots, ret, ran, table⟩ := h.compared
  rw [matchesToken, beq_iff_eq]
  exact RegistrationInput.compared_owner_iff (P := keccakP12Perm) (roster := roster)
    (top := top) (key := g.key) (old := Dg.zero) (stmt := g.statement inst top)
    (op := 0#64) (.inl rfl) h.opened ran table h.message

/-- The primary comparison and the actual selected signatures give
authorization over the registration computed from this particular row. -/
theorem Checked.authorize (h : Checked g inst top mem b c seats)
    (receipts : c.verify keccakP12Perm mem roster top g.key (arrBytes mem b 1312) seats = true)
    (matched : matchesToken g mem b = true) :
    g.Owned inst ∧ g.Authorized inst top mem b roster := by
  have opened := h.opened
  simp only [RegistrationInput.opens, Bool.and_eq_true] at opened
  have global := Receipts.global_of_verify (c := c) (seat := seats) opened.2 receipts
  exact ⟨h.owned, (h.comparison (roster := roster)).mpr ⟨matched, global⟩⟩

#assert_std_axioms Global.wellFormed Global.record_length checked_of_inspect Checked.comparison Checked.authorize
end PanZk.Zkvm.SolanaSquared.DirectoryEditChild.RegistrationUpload
